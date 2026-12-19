import ZilberPink.OJDirectTensor
import ZilberPink.OJSpecialization

/-!
# A fixed rational linear map for inverse interpolation

Use the monomials of the scale and the tensor product of
the input wedges. The rational matrix is fixed before the
choice of parameter, frame and scale function.
-/

namespace ZilberPink.OrbitDescent.Jet

open Matrix

noncomputable section

variable {l : ℕ}

private theorem linearize {I J : Type} [Fintype I] [Fintype J] (P : Matrix I J (Polynomial ℚ)) :
    ∃ (b : ℕ) (L : Matrix I (J × Fin (b+1)) ℚ), ∀ (u : ℂ) (v : J → ℂ),
      (P.map (evaluate u)).mulVec v = (L.map (algebraMap ℚ ℂ)).mulVec (fun t => u^t.2.val * v t.1) := by
  obtain ⟨b,hb⟩ := Finite.exists_le (fun t : I × J => (P t.1 t.2).natDegree)
  let L : Matrix I (J × Fin (b+1)) ℚ := fun i t => (P i t.1).coeff t.2.val
  refine ⟨b,L,fun u v => ?_⟩
  funext i
  change (∑ j, evaluate u (P i j) * v j) =
    ∑ t : J × Fin (b+1), algebraMap ℚ ℂ (L i t) * (u^t.2.val * v t.1)
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he := Polynomial.eval₂_eq_sum_range' (algebraMap ℚ ℂ) (Nat.lt_succ_of_le (hb (i,j))) u
  change evaluate u (P i j) = _ at he
  rw [he, ← Fin.sum_univ_eq_sum_range, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_assoc ..

/-- Combine the direct-sum wedge and the cleared inverse
matrix. The scale monomials are the affine Veronese
coordinates of the line through (1,u). -/
theorem exists_rational_interpolation_matrix (a : Fin l → ℚ) (r h : ℕ) :
    ∃ (b : ℕ) (L : Matrix (Rows l r h) (Choices l r h × Fin (b+1)) ℚ),
      ∀ (u : ℂ → ℂ) (B : Frame r h) (s : ℂ),
        transformed a u B s = (L.map (algebraMap ℚ ℂ)).mulVec
          (fun t => (u s)^t.2.val * inputWedge (rationalNodes a) s B t.1) := by
  obtain ⟨T,hT⟩ := exists_direct_matrix l r h
  let D := T.map (Int.castRingHom (Polynomial ℚ))
  have hd (w : ℂ) : D.map (evaluate w) = T.map (Int.castRingHom ℂ) := by
    ext i j
    exact map_intCast (evaluate w) (T i j)
  let P := clearedOperator a r (l*h) * D
  obtain ⟨b,L,hL⟩ := linearize P
  refine ⟨b,L,fun u B s => ?_⟩
  rw [← hL, show P = clearedOperator a r (l*h) * D from rfl, Matrix.map_mul,
    hd, ← mulVec_mulVec, hT]
  rfl

/-- The j-th scale monomial is one of the coordinates
of the b-th tensor power of the vector (1,u). -/
theorem scale_monomial (u : ℂ) (j b : ℕ) (hj : j ≤ b) :
    (∏ i : Fin b, if i.val < j then u else 1) = u^j := by
  induction b with
  | zero => simp [Nat.eq_zero_of_le_zero hj]
  | succ b ih =>
    by_cases he : j = b+1
    · subst j
      simp only [Fin.is_lt, ite_true, Finset.prod_const, Finset.card_fin]
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, if_neg (by omega : ¬ b < j), mul_one]
    exact ih (by omega)

open Filter
open scoped Topology

/-- Specialization of the output of the fixed rational map,
after removing a common power and a nowhere-zero germ. -/
theorem rational_jet_line {a : Fin l → ℚ} (ha : Function.Injective a) (r h : ℕ) :
    ∃ (b : ℕ) (L : Matrix (Rows l r h) (Choices l r h × Fin (b+1)) ℚ),
      ∀ (u : ℂ → ℂ) (B : Frame r h), Scale u → AnalyticAt ℂ u 0 →
        (∀ i j, AnalyticAt ℂ (fun z => B z i j) 0) → LinearIndependent ℂ (B 0).col →
        ∃ (m : ℕ) (v : ℂ → ℂ) (C : ℂ → PluckerVector l r h),
          AnalyticAt ℂ v 0 ∧ v 0 ≠ 0 ∧ AnalyticAt ℂ C 0 ∧ C 0 = plucker (column (l := l) B) ∧
          Represents (C 0) (jetSpace l B) ∧ C 0 ≠ 0 ∧
          (∀ᶠ s in 𝓝[≠] 0, Represents (C s) (sampledSpace (rationalNodes a) (u s) s B)) ∧
          ∀ᶠ s in 𝓝 0, (L.map (algebraMap ℚ ℂ)).mulVec
            (fun t => (u s)^t.2.val * inputWedge (rationalNodes a) s B t.1) = (s^m * v s) • C s := by
  obtain ⟨b,L,hL⟩ := exists_rational_interpolation_matrix a r h
  refine ⟨b,L,fun u B hu hau hB hi => ?_⟩
  simpa only [hL] using rational_specialization ha hu hau hB hi

end
end ZilberPink.OrbitDescent.Jet
