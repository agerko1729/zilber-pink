import ZilberPink.ABNTensor
import ZilberPink.HomogeneousTensors

/-!
# Squaring the Weil operator on padded tensor powers

The sign may depend on the number of unpadded slots.
In every coordinate it has absolute value one.
-/

namespace ZilberPink.Coordinates.Tensor

noncomputable section

variable {r m k : ℕ} {w : ℤ} {a : Fin r → ℤ}
    {Q : Matrix (Fin r) (Fin r) ℚ} {B : Mat r}

theorem norm_weil_twice (hB : B.det ≠ 0) (v : Word r m k → ℂ) :
    let M := rho m k (torusOperator w a B Complex.I)
    ‖M.mulVec (M.mulVec v)‖ = ‖v‖ := by
  dsimp only
  rw [Matrix.mulVec_mulVec,← rho_mul,← torusOperator_mul w a B hB,Complex.I_mul_I,
    show (-1:ℂ) = ((-1:ℝ):ℂ) by norm_num,torusOperator_real w a B hB (-1) (by norm_num),rho_scalar]
  let D : Matrix (Word r m k) (Word r m k) ℂ :=
    Matrix.diagonal (fun s => (((-1:ℝ):ℂ)^w)^degree s)
  change ‖D.mulVec v‖ = _
  have h (i) : ‖D.mulVec v i‖ = ‖v i‖ := by
    rw [show D = Matrix.diagonal _ from rfl,Matrix.mulVec_diagonal,norm_mul,norm_pow,norm_zpow]
    simp
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => (h i).le.trans (norm_le_pi_norm _ _)
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => (h i).ge.trans (norm_le_pi_norm _ _)

theorem torusOperator_of_weil (hB : Polarized w a Q B) :
    ((Q.map (algebraMap ℚ ℂ)).transpose)⁻¹ * weilForm w a Q B = torusOperator w a B Complex.I := by
  have hP : (Q.map (algebraMap ℚ ℂ)).transpose.det ≠ 0 := by
    have he : (Q.det : ℂ) = (Q.map (algebraMap ℚ ℂ)).det := (algebraMap ℚ ℂ).map_det Q
    rw [Matrix.det_transpose,← he]
    exact_mod_cast hB.nondegenerate
  rw [weilForm,← mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hP),one_mul]

end
end ZilberPink.Coordinates.Tensor
