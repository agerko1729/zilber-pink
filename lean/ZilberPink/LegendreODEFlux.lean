import ZilberPink.LegendreODEKernel

/-!
# The angular derivative in the Legendre differential equation
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

variable {z : ℂ}

def flux (z : ℂ) (t : ℝ) :=
  -((Real.sin t:ℂ) * (Real.cos t:ℂ) * kernel z t) / (4 * rad z t)

def differentialKernel (z : ℂ) (t : ℝ) :=
  z*(1-z)*secondKernel z t + (1-2*z)*firstKernel z t - kernel z t/4

theorem derivative_flux (h : z ∈ domain) (t : ℝ) :
    HasDerivAt (flux z) (differentialKernel z t) t := by
  have hs := (Real.hasDerivAt_sin t).ofReal_comp
  have hc := (Real.hasDerivAt_cos t).ofReal_comp
  have hr : HasDerivAt (rad z) (-2*z*(Real.sin t:ℂ)*(Real.cos t:ℂ)) t :=
    (((hs.pow 2).const_mul z).const_sub 1).congr_deriv (by norm_num; ring)
  have hk : HasDerivAt (kernel z)
      (kernel z t / rad z t * z * (Real.sin t:ℂ) * (Real.cos t:ℂ)) t := by
    have he := (inverseRoot_derivative (rad_mem h t)).comp t hr
    exact he.congr_deriv (by unfold inverseRoot kernel; ring)
  have hn := Complex.slitPlane_ne_zero (rad_mem h t)
  have he := ((hs.mul hc).mul hk).neg.div (hr.const_mul 4) (mul_ne_zero (by norm_num) hn)
  have ht : (Real.cos t:ℂ)^2 = 1-(Real.sin t:ℂ)^2 := by
    exact_mod_cast (show (Real.cos t)^2 = 1-(Real.sin t)^2 by linarith only [Real.sin_sq_add_cos_sq t])
  apply he.congr_deriv
  unfold differentialKernel secondKernel firstKernel
  simp only [Pi.mul_apply,Pi.neg_apply,Complex.ofReal_neg]
  field_simp
  unfold rad
  ring_nf
  rw [ht]
  ring

end
end ZilberPink.Legendre
