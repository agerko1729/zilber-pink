import ZilberPink.RationalAdvanceGram
import ZilberPink.RationalAdvanceSize
import ZilberPink.LieSubpower

/-!
# Projector denominators in a fixed polarizing marking

The constant in the Gram bound depends only on the polarization.
The estimate for the point Lie space also uses the Hodge indices.
-/

namespace ZilberPink.Coordinates.RationalAdvance

open Matrix Set Function Filter GradingProjector
open scoped Topology
noncomputable section

open EndHodge Tensor

theorem denominator_of_basis {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℚ) :
    ∃ C : ℕ, ∀ (U : Submodule ℂ (Vec n)) (P : Projector Q U),
      IsUnit (Q.map (algebraMap ℚ ℂ)).det →
      ∀ (s : ℕ), s ≤ n → ∀ A : Matrix (Fin n) (Fin s) ℤ,
        LinearIndependent ℂ (A.map (Int.castRingHom ℂ)).col →
        (A.map (Int.castRingHom ℂ)).mulVecLin.range = U →
        ∀ H : ℕ, (∀ i j, ‖(A i j:ℂ)‖ ≤ H) →
          ∃ d : ℤ, d ≠ 0 ∧ FixedSpan.Integral ((d:ℂ) • P.val) ∧ d.natAbs ≤ C*(1+H)^(2*n) := by
  obtain ⟨c,S,hc,hS⟩ := clear_form Q
  obtain ⟨M,hM⟩ := Finite.exists_le (fun ij : Fin n × Fin n => (S ij.1 ij.2).natAbs)
  have hm (i j : Fin n) : ‖(S i j:ℂ)‖ ≤ M := by
    have h : ((S i j).natAbs:ℝ) ≤ M := Nat.cast_le.mpr (hM (i,j))
    simpa only [Nat.cast_natAbs,Int.cast_abs,Complex.norm_intCast] using h
  refine ⟨n.factorial*((1+n)^2*(1+M))^n,fun U P hQ s hs A ha hu H hH => ?_⟩
  obtain ⟨hd,hi⟩ := gram_clears P hQ hc hS A ha hu
  exact ⟨_,hd,hi,gram_bound hs A S hH hm⟩

variable {r : ℕ}

theorem denominator_of_span (Q : Matrix (Fin r) (Fin r) ℚ) :
    ∃ C : ℕ, ∀ (R : Submodule ℂ (Mat r)) (P : Projector (form Q) (subspace R)),
      IsUnit ((form Q).map (algebraMap ℚ ℂ)).det →
      ∀ (I : Type) (T : I → Matrix (Fin r) (Fin r) ℤ),
        Submodule.span ℂ (range (fun i => (T i).map (Int.castRingHom ℂ))) = R →
        ∀ H : ℕ, (∀ i j k, ‖(T i j k:ℂ)‖ ≤ H) →
          ∃ d : ℤ, d ≠ 0 ∧ FixedSpan.Integral ((d:ℂ) • P.val) ∧ d.natAbs ≤ C*(1+H)^(2*(r*r)) := by
  obtain ⟨C,hC⟩ := denominator_of_basis (form Q)
  refine ⟨C,fun R P hQ I T hT H hH => ?_⟩
  let f := (unpackEquiv r).symm
  let g := fun i => (T i).map (Int.castRingHom ℂ)
  have hs : Submodule.span ℂ (range (f ∘ g)) = subspace R := by
    rw [range_comp]
    change Submodule.span ℂ (f.toLinearMap '' range g) = _
    change Submodule.span ℂ (range g) = R at hT
    rw [←Submodule.map_span,hT]
    exact (Submodule.comap_equiv_eq_map_symm (unpackEquiv r) R).symm
  obtain ⟨v,hv,he,hi⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (range (f ∘ g))
  let s := Module.finrank ℂ (Submodule.span ℂ (range (f ∘ g)))
  have hl : s ≤ r*r := by
    unfold s
    rw [hs]
    simpa [Vec] using (subspace R).finrank_le
  choose b hb using hv
  let A : Matrix (Fin (r*r)) (Fin s) ℤ := fun i j =>
    T (b j) (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  have ha : (A.map (Int.castRingHom ℂ)).col = v := funext hb
  refine hC _ P hQ s hl A (by rwa [ha]) ?_ H (fun i j => hH _ _ _)
  rw [range_mulVecLin,ha,he,hs]

private theorem multiply_bound (a b d n k : ℕ) :
    a*(1+b*(1+k)^d)^n ≤ a*(1+b)^n*(1+k)^(d*n) := by
  rw [pow_mul,mul_assoc,←mul_pow,add_mul,one_mul]
  gcongr
  exact one_le_pow₀ (by omega)

theorem denominator_of_hodge_height (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ) :
    ∃ C N : ℕ, ∀ (B : Mat r) (hB : Polarized w a Q B)
      (P : Projector (form Q) (subspace (lieSpace (rational_pointGroup w a B hB.basis)))),
        ∃ d : ℤ, d ≠ 0 ∧ FixedSpan.Integral ((d:ℂ) • P.val) ∧
          d.natAbs ≤ C * (1+pointBasisHeight w a B)^N := by
  obtain ⟨c,hc⟩ := denominator_of_span Q
  let p := basisFormats r (MatrixWords.characterDegree w a)
  obtain ⟨C,N,_,h⟩ := uniform_integral_lie_basis r p.1 (3*p.2)
  obtain ⟨b,hb⟩ := exists_nat_ge C
  refine ⟨c*(1+b)^(2*(r*r)),N*(2*(r*r)),fun B hB P => ?_⟩
  let k := pointBasisHeight w a B
  obtain ⟨D,hm,hk,hv⟩ := detector_of_pointBasisHeight hB
  obtain ⟨l,_,T,_,hs,ht⟩ := h (rational_pointGroup w a B hB.basis) D hm.le hk k (Nat.cast_nonneg _) hv
  have he : C*(1+(k:ℝ))^N ≤ (b*(1+k)^N:ℕ) := by
    push_cast
    gcongr
  obtain ⟨d,hd,hi,hsize⟩ := hc _ P (EndHodge.polarized hB).form_unit (Fin l) T hs _
    (fun i j k => (ht i j k).trans he)
  exact ⟨d,hd,hi,hsize.trans (multiply_bound c b N (2*(r*r)) k)⟩

end
end ZilberPink.Coordinates.RationalAdvance
