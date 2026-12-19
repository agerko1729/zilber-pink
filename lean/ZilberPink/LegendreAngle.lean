import Mathlib.Tactic.LinearCombination
import ZilberPink.LegendreAverage

/-!
# Separation of the two radicands from opposite rays
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

theorem positive_everywhere {f : ℝ → ℝ} (hc : Continuous f) (hn : ∀ t, f t ≠ 0) (hp : 0 < f 0) (t : ℝ) :
    0 < f t := by
  by_contra! h
  obtain ⟨u,hu⟩ := intermediate_value_univ t 0 hc ⟨h,hp.le⟩
  exact hn u hu

/-- If the parameter is nonreal, cancellation of the imaginary
parts in a nonnegative combination leaves a positive real number. -/
theorem not_opposite {z : ℂ} (hz : z ∈ domain) (hw : 1-z ∈ domain) (s t : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    rad z s + u * rad (1-z) t ≠ 0 := by
  intro he
  have hr := congrArg Complex.re he
  have hi := congrArg Complex.im he
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.zero_re] at hr
  by_cases hh : z.im = 0
  · have hs : (rad z s).im = 0 := by rw [rad_im,hh,zero_mul,neg_zero]
    have ht : (rad (1-z) t).im = 0 := by rw [rad_im,Complex.sub_im,Complex.one_im,hh,sub_self,zero_mul,neg_zero]
    have hl := (Complex.mem_slitPlane_iff.mp (rad_mem hz s)).resolve_right (not_ne_iff.mpr hs)
    have hm := (Complex.mem_slitPlane_iff.mp (rad_mem hw t)).resolve_right (not_ne_iff.mpr ht)
    exact (add_pos_of_pos_of_nonneg hl (mul_nonneg hu hm.le)).ne' hr
  simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
    rad_im,Complex.sub_im,Complex.one_im,zero_sub,Complex.zero_im] at hi
  have hx : Real.sin s ^ 2 = u * Real.sin t ^ 2 := by
    apply mul_left_cancel₀ hh
    linear_combination -hi
  rw [rad_re,rad_re,Complex.sub_re,Complex.one_re,hx] at hr
  nlinarith only [hr,mul_nonneg hu (sub_nonneg.mpr (Real.sin_sq_le_one t))]
end
end ZilberPink.Legendre
