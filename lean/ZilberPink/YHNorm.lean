import ZilberPink.YHGradient

/-!
# A direction-independent majorant in the plane
-/

namespace ZilberPink.Energy.Hermitian

open scoped Matrix.Norms.Elementwise ComplexOrder

variable {r : ℕ} {H : ℂ → Mat r} {v : Vec r} {z : ℂ}

theorem norm_le_axes (f : ℂ →L[ℝ] ℝ) : ‖f‖ ≤ |f 1| + |f Complex.I| := by
  refine f.opNorm_le_bound (add_nonneg (abs_nonneg _) (abs_nonneg _)) fun w => ?_
  have h : w.re • (1 : ℂ) + w.im • Complex.I = w := by
    simpa only [Complex.real_smul, mul_one] using Complex.re_add_im w
  have he : f w = w.re * f 1 + w.im * f Complex.I := by
    conv_lhs => rw [← h, map_add, map_smul, map_smul]
    rfl
  rw [he, Real.norm_eq_abs, mul_comm (|f 1| + |f Complex.I|), mul_add]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm w) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm w) (abs_nonneg _))

theorem logNorm_gradient (ha : DifferentiableAt ℝ H z) (hh : (H z).PosDef) (hv : v ≠ 0) :
    ‖fderiv ℝ (fun t => logNorm (H t) v) z‖ ≤ Real.sqrt (density H z) := by
  have ht (u : ℂ) (hu : cartanSq (H z) (fderiv ℝ H z u) ≤ density H z) :
      |fderiv ℝ (fun t => logNorm (H t) v) z u| ≤ Real.sqrt (density H z) / 2 :=
    (logNorm_direction ha hh hv u).trans (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hu) (by norm_num))
  have h₁ := ht 1 (le_add_of_nonneg_right (cartanSq_nonneg hh _))
  have h₂ := ht Complex.I (le_add_of_nonneg_left (cartanSq_nonneg hh _))
  exact (norm_le_axes _).trans ((add_le_add h₁ h₂).trans_eq (add_halves _))

end ZilberPink.Energy.Hermitian
