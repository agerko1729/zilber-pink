import ZilberPink.LegendreComplement
import ZilberPink.LegendreRatio

/-!
# Pfaff transformation of the elliptic integral and interchange of the periods
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

theorem K_T {z : ℂ} (h : z.im ≠ 0) : K (T z) = Complex.sqrt (1-z) * K z := by
  unfold K
  simp only [kernel_T h,intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_sub_left,
    sub_self,sub_zero]

theorem K_T_sq {z : ℂ} (h : z.im ≠ 0) : (K (T z))^2 = (1-z) * (K z)^2 := by
  rw [K_T h,mul_pow,sqrt_sq]

theorem tau_ne {z : ℂ} (h : z ∈ cut) : tau z ≠ 0 :=
  fun he => (tau_upper h.1 h.2).ne' (congrArg Complex.im he)

theorem tau_S {z : ℂ} (h : z ∈ cut) : tau (S z) = -1 / tau z := by
  apply (eq_div_iff (tau_ne h)).mpr
  unfold tau S
  rw [sub_sub_cancel]
  have ha := K_ne h.1
  have hb := K_ne h.2
  field_simp
  simp
end
end ZilberPink.Legendre
