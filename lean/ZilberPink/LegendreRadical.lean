import ZilberPink.LegendreIntegral

/-!
# The chosen root of the elliptic integrand has positive real part
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

theorem sqrt_sq (v : ℂ) : (Complex.sqrt v)^2 = v := Complex.cpow_nat_inv_pow v two_ne_zero

theorem sqrt_pos {v : ℂ} (h : v ∈ Complex.slitPlane) : 0 < (Complex.sqrt v).re := by
  have h₀ : 0 ≤ (Complex.sqrt v).re := by
    rw [Complex.sqrt,Complex.cpow_inv_two_re]
    exact Real.sqrt_nonneg _
  refine lt_of_le_of_ne h₀ fun he => ?_
  have hr := congrArg Complex.re (sqrt_sq v)
  have hi := congrArg Complex.im (sqrt_sq v)
  simp only [pow_two,Complex.mul_re,Complex.mul_im,← he,mul_zero,zero_mul,add_zero,zero_sub] at hr hi
  rcases Complex.mem_slitPlane_iff.mp h with h | h
  · nlinarith only [hr,h,sq_nonneg (Complex.sqrt v).im]
  · exact h hi.symm

theorem sqrt_ne {v : ℂ} (h : v ∈ Complex.slitPlane) : Complex.sqrt v ≠ 0 :=
  fun he => (sqrt_pos h).ne' (congrArg Complex.re he)

theorem kernel_pos {z : ℂ} (h : z ∈ domain) (t : ℝ) : 0 < (kernel z t).re := by
  rw [kernel,Complex.inv_re]
  exact div_pos (sqrt_pos (rad_mem h t)) (Complex.normSq_pos.mpr (sqrt_ne (rad_mem h t)))

theorem kernel_sq (z : ℂ) (t : ℝ) : (kernel z t)^2 = (rad z t)⁻¹ := by
  rw [kernel,inv_pow,sqrt_sq]

theorem continuous_kernel {z : ℂ} (h : z ∈ domain) : Continuous (kernel z) := by
  have hr : Continuous (rad z) := continuous_const.sub
    (continuous_const.mul ((Complex.continuous_ofReal.comp Real.continuous_sin).pow 2))
  apply continuous_iff_continuousAt.mpr
  intro t
  exact ((Complex.differentiableAt_sqrt (rad_mem h t)).continuousAt.comp hr.continuousAt).inv₀
    (sqrt_ne (rad_mem h t))
end
end ZilberPink.Legendre
