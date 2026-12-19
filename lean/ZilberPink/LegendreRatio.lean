import ZilberPink.LegendreAngle

/-!
# The elliptic period ratio takes values in the upper half-plane
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

theorem kernel_ratio {z : ℂ} (hz : z ∈ domain) (hw : 1-z ∈ domain) (s t : ℝ) :
    0 < (kernel (1-z) t / kernel z s).re := by
  let f := fun u : ℝ => kernel (1-z) u / kernel z s
  have hc : Continuous (fun u => (f u).re) := Complex.continuous_re.comp ((continuous_kernel hw).div_const _)
  have h₀ : 0 < (f 0).re := by
    have he : kernel (1-z) 0 = 1 := by simp [kernel,rad]
    simpa only [f,he] using re_div_pos_symm (show 0 < (kernel z s / 1).re by simpa using kernel_pos hz s)
  refine positive_everywhere hc (fun u he => ?_) h₀ t
  have hv : (f u)^2 = rad z s / rad (1-z) u := by
    rw [show f u = kernel (1-z) u / kernel z s from rfl,div_pow,kernel_sq,kernel_sq,inv_div_inv]
  have hj : (f u)^2 = -((f u).im ^ 2 : ℝ) := by
    apply Complex.ext
    · simp only [pow_two,Complex.mul_re,he,zero_mul,zero_sub,Complex.neg_re,Complex.ofReal_re]
    · simp only [pow_two,Complex.mul_im,he,mul_zero,zero_mul,add_zero,Complex.neg_im,Complex.ofReal_im,neg_zero]
  have hl := (eq_div_iff (Complex.slitPlane_ne_zero (rad_mem hw u))).mp (hj.symm.trans hv)
  apply not_opposite hz hw s u (sq_nonneg (f u).im)
  linear_combination -hl

def tau (z : ℂ) : ℂ := Complex.I * (K (1-z) / K z)

theorem tau_upper {z : ℂ} (hz : z ∈ domain) (hw : 1-z ∈ domain) : 0 < (tau z).im := by
  rw [tau,Complex.I_mul_im]
  apply K_div_pos hw
  intro t
  exact re_div_pos_symm (K_div_pos hz (fun s => re_div_pos_symm (kernel_ratio hz hw s t)))
end
end ZilberPink.Legendre
