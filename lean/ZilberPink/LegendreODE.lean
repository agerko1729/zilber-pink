import ZilberPink.LegendreODEFlux
import ZilberPink.LegendreODEIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Picard–Fuchs equation of the complete elliptic integral
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

variable {z : ℂ}

theorem ode_K (h : z ∈ domain) : z*(1-z)*deriv (deriv K) z + (1-2*z)*deriv K z - K z/4 = 0 := by
  obtain ⟨ha,hb,hc⟩ := integrable_kernels h
  have hf := hc.const_mul (z*(1-z))
  have hg := hb.const_mul (1-2*z)
  have hk := ha.div_const 4
  have he : (∫ t in (0:ℝ)..Real.pi/2, differentialKernel z t) = flux z (Real.pi/2) - flux z 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => derivative_flux h t) ((hf.add hg).sub hk)
  simp only [flux,Real.cos_pi_div_two,Real.sin_zero,Complex.ofReal_zero,mul_zero,zero_mul,neg_zero,zero_div,sub_zero] at he
  unfold differentialKernel at he
  rw [intervalIntegral.integral_sub (hf.add hg) hk,intervalIntegral.integral_add hf hg,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,intervalIntegral.integral_div] at he
  rw [(hasDerivAt_deriv_K h).deriv,(hasDerivAt_K h).deriv]
  exact he

end
end ZilberPink.Legendre
