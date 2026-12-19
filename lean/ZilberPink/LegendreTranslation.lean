import ZilberPink.LegendreDerivative

/-!
# The change in the elliptic period under the second involution is locally constant
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

def delta (z : ℂ) := tau (T z) - tau z

theorem den_T {z : ℂ} (h : z.im ≠ 0) : den (T z) = -den z/(z-1)^2 := by
  unfold den
  rw [K_T_sq h]
  unfold T
  field_simp [sub_ne_zero.mpr (nonreal_ne_one h)]
  ring

theorem delta_deriv {z : ℂ} (h : z.im ≠ 0) : HasDerivAt delta 0 z := by
  have hz := cut_nonreal h
  have ht := cut_nonreal (T_im_ne h)
  have he := ((tau_deriv ht).comp z (T_deriv (nonreal_ne_one h))).sub (tau_deriv hz)
  apply he.congr_deriv
  rw [W_eq ht hz,den_T h]
  field_simp [den_ne hz,sub_ne_zero.mpr (nonreal_ne_one h)]
  ring

def upper : Set ℂ := {z | 0 < z.im}

theorem open_upper : IsOpen upper := isOpen_lt continuous_const Complex.continuous_im

theorem connected_upper : IsPreconnected upper :=
  ((convex_Ioi (0:ℝ)).linear_preimage Complex.imCLM.toLinearMap).isPreconnected

def translation := delta Complex.I

theorem delta_upper {z : ℂ} (h : 0 < z.im) : delta z = translation :=
  open_upper.is_const_of_deriv_eq_zero connected_upper
    (fun _ hu => (delta_deriv hu.ne').differentiableAt.differentiableWithinAt)
    (fun _ hu => (delta_deriv hu.ne').deriv) h (by simp [upper])

theorem T_neg {z : ℂ} (h : 0 < z.im) : (T z).im < 0 := by
  rw [T_im]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos h) (Complex.normSq_pos.mpr (sub_ne_zero.mpr (nonreal_ne_one h.ne')))

theorem delta_lower {z : ℂ} (h : z.im < 0) : delta z = -translation := by
  have ht : 0 < (T z).im := by
    rw [T_im]
    exact div_pos (neg_pos.mpr h) (Complex.normSq_pos.mpr (sub_ne_zero.mpr (nonreal_ne_one h.ne)))
  rw [← delta_upper ht,delta,delta,T_T (nonreal_ne_one h.ne),neg_sub]
end
end ZilberPink.Legendre
