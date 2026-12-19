import ZilberPink.ZCRadial
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The logarithmic radial parameter of the end model
-/

namespace ZilberPink.Energy.Hermitian

variable {p z : ℂ} (h : z ≠ p)

include h

private theorem radius_smooth : ContDiffAt ℝ 1 (fun w => ‖w - p‖) z :=
  (contDiffAt_norm ℝ (sub_ne_zero.mpr h)).comp z (contDiffAt_id.sub contDiffAt_const)

theorem depth_smooth : ContDiffAt ℝ 1 (depth p) z := by
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  exact (contDiffAt_const.add (((radius_smooth h).log hn).pow 2)).sqrt (by positivity)

theorem depth_bound : ‖fderiv ℝ (depth p) z‖ ≤ 1 / ‖z - p‖ := by
  let x := ‖z - p‖
  have hx : 0 < x := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  let L := Real.log x
  let s := depth p z
  have hs : 0 < s := zero_lt_one.trans_le (depth_one_le p z)
  have he : s ^ 2 = 1 + L ^ 2 := depth_sq p z
  have hl : |L| ≤ s := by rw [← sq_le_sq₀ (abs_nonneg _) hs.le, sq_abs, he]; linarith
  let F := fun t : ℝ => Real.sqrt (1 + Real.log t ^ 2)
  have hf : HasDerivAt F (L / (s * x)) x := by
    have h' := (((Real.hasDerivAt_log hx.ne').pow 2).const_add 1).sqrt
      (show 1 + Real.log x ^ 2 ≠ 0 by positivity)
    refine h'.congr_deriv ?_
    change 2 * L ^ 1 * x⁻¹ / (2 * s) = _
    field_simp
  have hk : LipschitzWith 1 (fun w : ℂ => ‖w - p‖) := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm, Real.norm_eq_abs, sub_sub_sub_cancel_right]
      using abs_norm_sub_norm_le (a - p) (b - p)
  have hd := ((radius_smooth h).differentiableAt one_ne_zero).hasFDerivAt
  change ‖fderiv ℝ (F ∘ fun w => ‖w - p‖) z‖ ≤ 1 / x
  rw [(hf.comp_hasFDerivAt z hd).fderiv, norm_smul]
  refine (mul_le_of_le_one_right (norm_nonneg _) (norm_fderiv_le_of_lipschitz ℝ hk)).trans ?_
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hs hx), div_le_div_iff₀ (mul_pos hs hx) hx, one_mul]
  exact mul_le_mul_of_nonneg_right hl hx.le

end ZilberPink.Energy.Hermitian
