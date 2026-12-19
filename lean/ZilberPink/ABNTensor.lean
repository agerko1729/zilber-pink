import ZilberPink.ABNGram

/-!
# Tensor coordinates controlled by the diagonal of the Weil form

A balanced tensor is fixed by the Weil operator. Applying
the inverse of the fixed transpose polarization therefore
recovers the tensor from the action of the positive form.
-/

namespace ZilberPink.Coordinates.Tensor

open scoped ComplexOrder
noncomputable section

variable {r : ℕ} (m k : ℕ)

private theorem norm_prod_le_pow {d : ℕ} (f : Fin d → ℂ) {U : ℝ} (h : ∀ i, ‖f i‖ ≤ U) :
    ‖∏ i, f i‖ ≤ U^d := by
  rw [norm_prod]
  exact (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => h i)).trans_eq (by simp)

theorem rho_diag_bound {A : Mat r} (hA : A.PosDef) {U : ℝ} (hU : 1 ≤ U)
    (h : ∀ i, (A i i).re ≤ U) (i : Word r m k) :
    (rho m k A i i).re ≤ U^(m*k) := by
  have hp (j : Option (Fin r)) : ‖pad A j j‖ ≤ U := by
    cases j with
    | none => simpa only [pad,norm_one] using hU
    | some j => simpa only [pad,norm_diag_of_posSemidef hA.posSemidef] using h j
  have ha (j : Slot r m) : ‖act m A j j‖ ≤ U^m := norm_prod_le_pow _ (fun l => hp (j l))
  rw [← norm_diag_of_posSemidef (rho_posDef m k hA).posSemidef,pow_mul]
  simp only [rho,Plucker.power,Stack.block,if_true]
  exact norm_prod_le_pow _ (fun l => ha (i l).1)

theorem polynomial_pair_bound (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (B : Mat r) (U : ℕ), Polarized w a Q B → 1 ≤ U →
      (∀ i, (weilForm w a Q B i i).re ≤ (U : ℝ)) → ∀ v, IntegralVec v → Balanced w a B v →
        ∀ H : ℕ, (pair m k Q v v).re ≤ (H : ℝ)^2 → ‖v‖ ≤ (C * U^(m*k) * H : ℕ) := by
  let P := (Q.map (algebraMap ℚ ℂ)).transpose
  let L := (rho m k P⁻¹).mulVecLin.toContinuousLinearMap
  obtain ⟨C,hC⟩ := exists_nat_ge (max 1 ‖L‖)
  have hC' : (1 : ℝ) ≤ C := (le_max_left _ _).trans hC
  refine ⟨C,by exact_mod_cast hC',?_⟩
  intro B U hB hU hb v hv hv' H hH
  let W := weilForm w a Q B
  let A := rho m k W
  have hW : W.PosDef := weil_posDef hB
  have hA : A.PosSemidef := (rho_posDef m k hW).posSemidef
  have he : A.mulVec v = (rho m k P).mulVec v := by
    rw [show A = rho m k (P * torusOperator w a B Complex.I) from rfl,
      rho_mul,← Matrix.mulVec_mulVec,hv'.weil_fixed hB.basis]
  have hq : dotProduct (star v) (A.mulVec v) = pair m k Q v v := by
    rw [he,hv.real,show P = (Q.map (algebraMap ℚ ℂ)).transpose from rfl,rho_transpose,Matrix.dotProduct_transpose_mulVec]
    rfl
  have hu : (1 : ℝ) ≤ U := by exact_mod_cast hU
  let K := (U : ℝ)^(m*k)
  have hK : 1 ≤ K := one_le_pow₀ hu
  have bound : ‖A.mulVec v‖ ≤ K * H := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    have hh : ‖A.mulVec v i‖^2 ≤ (K * H)^2 := calc
      _ ≤ (A i i).re * (dotProduct (star v) (A.mulVec v)).re := coordinate_gram hA v i
      _ ≤ (A i i).re * (H : ℝ)^2 := mul_le_mul_of_nonneg_left (hq ▸ hH) (Complex.nonneg_iff.mp hA.diag_nonneg).1
      _ ≤ K^2 * (H : ℝ)^2 := mul_le_mul_of_nonneg_right
        ((rho_diag_bound m k hW hu hb i).trans (show K ≤ K^2 by nlinarith only [hK])) (sq_nonneg _)
      _ = _ := (mul_pow ..).symm
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hh
  have hP : P.det ≠ 0 := by
    have he : (Q.det : ℂ) = (Q.map (algebraMap ℚ ℂ)).det := (algebraMap ℚ ℂ).map_det Q
    rw [show P = (Q.map (algebraMap ℚ ℂ)).transpose from rfl,Matrix.det_transpose,← he]
    exact_mod_cast hB.nondegenerate
  have hL : L (A.mulVec v) = v := by
    change (rho m k P⁻¹).mulVec (A.mulVec v) = v
    rw [he,Matrix.mulVec_mulVec,← rho_mul,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hP),rho_one,Matrix.one_mulVec]
  have hh := (L.le_opNorm (A.mulVec v)).trans (mul_le_mul ((le_max_right _ _).trans hC) bound (norm_nonneg _) (by positivity))
  simpa only [hL,K,Nat.cast_mul,Nat.cast_pow,mul_assoc] using hh

end
end ZilberPink.Coordinates.Tensor
