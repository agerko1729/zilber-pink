import ZilberPink.LegendreWronskian

/-!
# The elliptic period has nowhere vanishing derivative on the cut plane
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

variable {z : ℂ}

theorem analytic_S : AnalyticAt ℂ S z := analyticAt_const.sub analyticAt_id

theorem analytic_T (h : z ≠ 1) : AnalyticAt ℂ T z :=
  analyticAt_id.div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr h)

theorem analytic_tau (h : z ∈ cut) : AnalyticAt ℂ tau z :=
  analyticAt_const.mul (((analytic_K h.2).comp analytic_S).div (analytic_K h.1) (K_ne h.1))

def den (z : ℂ) := z*(1-z)*K z^2

theorem den_ne (h : z ∈ cut) : den z ≠ 0 :=
  mul_ne_zero (mul_ne_zero (cut_ne_zero h) (sub_ne_zero.mpr (cut_ne_one h).symm)) (pow_ne_zero _ (K_ne h.1))

theorem tau_deriv (h : z ∈ cut) : HasDerivAt tau (-Complex.I * W z / den z) z := by
  have ha := (analytic_K h.1).differentiableAt.hasDerivAt
  have hb := (analytic_K h.2).differentiableAt.hasDerivAt
  have he := (hasDerivAt_id z).const_sub 1
  have hd := ((hb.comp z he).div ha (K_ne h.1)).const_mul Complex.I
  apply hd.congr_deriv
  simp only [W,den,Function.comp_apply]
  field_simp [cut_ne_zero h,sub_ne_zero.mpr (cut_ne_one h).symm,K_ne h.1]
  ring

theorem tau_deriv_ne (h : z ∈ cut) : deriv tau z ≠ 0 := by
  rw [(tau_deriv h).deriv]
  exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (W_ne h)) (den_ne h)

theorem T_deriv (h : z ≠ 1) : HasDerivAt T (-1/(z-1)^2) z := by
  have hd := (hasDerivAt_id z).div ((hasDerivAt_id z).sub_const 1) (sub_ne_zero.mpr h)
  exact hd.congr_deriv (by simp only [id_eq]; ring)
end
end ZilberPink.Legendre
