import ZilberPink.ACNVector
import ZilberPink.ACCCoefficients

/-!
# Linear dependence of the displacement equations on the vector

The same integer polynomials evaluate the tensor displacement
over the complex numbers and the dyadic integers.
-/

namespace ZilberPink.Coordinates.Tensor.BKUDetector

open MvPolynomial DyadicOrbit.MatrixRows DyadicOrbit.ShortRows
noncomputable section

variable {K : Type} [CommRing K] {r m k : ℕ}

private abbrev Pol (r : ℕ) := MvPolynomial (Fin r × Fin r) ℤ

private def universalMatrix (r : ℕ) : Matrix (Fin r) (Fin r) (Pol r) := fun i j => X (i,j)

private def entry (s t : Word r m k) : Pol r :=
  tensorOver m k (universalMatrix r) s t - if s = t then 1 else 0

private theorem eval_entry (s t : Word r m k) (T : Matrix (Fin r) (Fin r) K) :
    eval₂ (Int.castRingHom K) (coordinates T) (entry s t) =
      tensorOver m k T s t - if s = t then 1 else 0 := by
  classical
  let φ := eval₂Hom (Int.castRingHom K) (coordinates T)
  have h : φ (tensorOver m k (universalMatrix r) s t) = tensorOver m k T s t := by
    unfold tensorOver
    rw [map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs
    · rw [map_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      generalize (s i).1 j = u
      generalize (t i).1 j = v
      cases u <;> cases v
      · exact map_one φ
      · exact map_zero φ
      · exact map_zero φ
      · exact eval₂_X ..
    · exact map_zero φ
  change φ (entry s t) = _
  rw [entry,map_sub,h]
  split_ifs <;> simp

private theorem degree_entry (s t : Word r m k) : (entry s t).totalDegree ≤ m*k := by
  classical
  unfold entry
  refine (totalDegree_sub ..).trans (max_le ?_ (by split_ifs <;> simp))
  unfold tensorOver
  apply (totalDegree_finsetProd ..).trans
  refine le_trans (Finset.sum_le_sum (g := fun _ => m) (fun i _ => ?_)) (by simp [mul_comm])
  split_ifs
  · apply (totalDegree_finsetProd ..).trans
    refine le_trans (Finset.sum_le_sum (g := fun _ => 1) (fun j _ => ?_)) (by simp)
    generalize (s i).1 j = u
    generalize (t i).1 j = v
    cases u <;> cases v
    · exact totalDegree_one.le.trans (Nat.zero_le _)
    · exact totalDegree_zero.le.trans (Nat.zero_le _)
    · exact totalDegree_zero.le.trans (Nat.zero_le _)
    · exact (totalDegree_X _).le
  · simp

private def entryColumn (s t : Word r m k) : ZVec (Poly.width r (m*k)) :=
  (Poly.decode ℤ r (m*k)).symm ⟨entry s t,(mem_restrictTotalDegree _ _ _).mpr (degree_entry s t)⟩

def displacement (v : Word r m k → ℤ) (s : Word r m k) : ZVec (Poly.width r (m*k)) :=
  ∑ t, v t • entryColumn s t

theorem eval_displacement (v : Word r m k → ℤ) (s : Word r m k) (T : Matrix (Fin r) (Fin r) K) :
    eval₂ (Int.castRingHom K) (coordinates T) (Poly.decode ℤ r (m*k) (displacement v s)).val =
      (tensorOver m k T).mulVec (integralLift v K) s - (v s:K) := by
  classical
  let Φ := ((eval₂Hom (Int.castRingHom K) (coordinates T)).toAddMonoidHom.toIntLinearMap.comp
    (Poly ℤ r (m*k)).subtype).comp (Poly.decode ℤ r (m*k)).toLinearMap
  have he (t) : Φ (entryColumn s t) = tensorOver m k T s t - if s = t then 1 else 0 := by
    change eval₂ _ _ (Poly.decode ℤ r (m*k) (entryColumn s t)).val = _
    rw [entryColumn,LinearEquiv.apply_symm_apply]
    exact eval_entry s t T
  change Φ (displacement v s) = _
  rw [displacement,map_sum]
  simp only [map_smul,he]
  simp only [zsmul_eq_mul,mul_sub,mul_ite,mul_one,mul_zero,Finset.sum_sub_distrib,
    Finset.sum_ite_eq,Finset.mem_univ,if_true,Matrix.mulVec,dotProduct,integralLift]
  simp only [mul_comm]

private theorem natAbs_sum {ι : Type} (v : ι → ℤ) (s : Finset ι) :
    (∑ i ∈ s, v i).natAbs ≤ ∑ i ∈ s, (v i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx,Finset.sum_insert hx]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

theorem displacement_bound (r m k : ℕ) :
    ∃ C : ℕ, ∀ (v : Word r m k → ℤ) (H : ℕ), (∀ i, (v i).natAbs ≤ H) →
      ∀ s, height (displacement v s) ≤ C * H := by
  obtain ⟨C,hC⟩ := Finite.exists_le fun s : Word r m k => ∑ t, height (entryColumn s t)
  refine ⟨C,fun v H hv s => le_trans ?_ (Nat.mul_le_mul_right H (hC s))⟩
  simp only [height,displacement,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => (natAbs_sum _ _).trans (Finset.sum_le_sum fun t _ => ?_)
  rw [Int.natAbs_mul,mul_comm]
  exact Nat.mul_le_mul_left _ (hv t)

end
end ZilberPink.Coordinates.Tensor.BKUDetector
