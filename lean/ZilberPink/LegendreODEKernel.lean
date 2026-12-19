import ZilberPink.LegendreIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp

/-!
# Derivatives of the Legendre integrand
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

variable {z : ℂ}

def inverseRoot (x : ℂ) := (Complex.sqrt x)⁻¹

theorem inverseRoot_derivative {x : ℂ} (hx : x ∈ Complex.slitPlane) :
    HasDerivAt inverseRoot (-inverseRoot x / (2*x)) x := by
  have he : inverseRoot = fun y : ℂ => y ^ (-(2:ℂ)⁻¹) := by
    funext y
    exact (Complex.cpow_neg y _).symm
  rw [he]
  have h := (Complex.hasStrictDerivAt_cpow_const (c := -(2:ℂ)⁻¹) hx).hasDerivAt
  rw [Complex.cpow_sub _ _ (Complex.slitPlane_ne_zero hx),Complex.cpow_one] at h
  exact h.congr_deriv (by ring)

def firstKernel (z : ℂ) (t : ℝ) := kernel z t * (Real.sin t:ℂ)^2 / (2 * rad z t)
def secondKernel (z : ℂ) (t : ℝ) := 3 * kernel z t * (Real.sin t:ℂ)^4 / (4 * (rad z t)^2)

theorem derivative_rad (z : ℂ) (t : ℝ) : HasDerivAt (fun w => rad w t) (-((Real.sin t:ℂ)^2)) z := by
  simpa only [rad,id_eq,one_mul] using ((hasDerivAt_id z).mul_const ((Real.sin t:ℂ)^2)).const_sub 1

theorem derivative_kernel (h : z ∈ domain) (t : ℝ) :
    HasDerivAt (fun w => kernel w t) (firstKernel z t) z := by
  have hu := (inverseRoot_derivative (rad_mem h t)).comp z (derivative_rad z t)
  exact hu.congr_deriv (by unfold firstKernel kernel inverseRoot; ring)

theorem derivative_firstKernel (h : z ∈ domain) (t : ℝ) :
    HasDerivAt (fun w => firstKernel w t) (secondKernel z t) z := by
  have hr := Complex.slitPlane_ne_zero (rad_mem h t)
  have hu := ((derivative_kernel h t).mul_const ((Real.sin t:ℂ)^2)).div
    ((derivative_rad z t).const_mul 2) (mul_ne_zero (by norm_num) hr)
  apply hu.congr_deriv
  unfold firstKernel secondKernel
  field_simp
  ring

theorem kernel_continuity (h : z ∈ domain) (t : ℝ) :
    ContinuousAt (uncurry kernel) (z,t) ∧ ContinuousAt (uncurry firstKernel) (z,t) ∧
      ContinuousAt (uncurry secondKernel) (z,t) := by
  have hs : ContinuousAt (fun v : ℂ × ℝ => (Real.sin v.2:ℂ)) (z,t) := by fun_prop
  have hr : ContinuousAt (uncurry rad) (z,t) := continuousAt_const.sub (continuousAt_fst.mul (hs.pow _))
  have hn := Complex.slitPlane_ne_zero (rad_mem h t)
  have hk : ContinuousAt (uncurry kernel) (z,t) :=
    (inverseRoot_derivative (rad_mem h t)).continuousAt.comp_of_eq hr rfl
  refine ⟨hk,(hk.mul (hs.pow 2)).div (continuousAt_const.mul hr) (mul_ne_zero (by norm_num) hn),?_⟩
  exact ((continuousAt_const.mul hk).mul (hs.pow 4)).div (continuousAt_const.mul (hr.pow 2))
    (mul_ne_zero (by norm_num) (pow_ne_zero _ hn))

end
end ZilberPink.Legendre
