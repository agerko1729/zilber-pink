import ZilberPink.LegendreAngle
import ZilberPink.LegendrePermute

/-!
# Reversing the integration variable under the Pfaff transformation
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

theorem rad_complement {z : ℂ} (h : z ≠ 1) (t : ℝ) :
    (1-z) * rad (T z) t = rad z (Real.pi/2 - t) := by
  rw [rad,rad,Real.sin_pi_div_two_sub]
  have he : (Real.sin t : ℂ)^2 + (Real.cos t : ℂ)^2 = 1 := by exact_mod_cast Real.sin_sq_add_cos_sq t
  have hh : (1-z) * T z = -z := by unfold T; field_simp [sub_ne_zero.mpr h]; ring
  rw [mul_sub,mul_one,← mul_assoc,hh]
  linear_combination z*he

theorem kernel_ne {z : ℂ} (h : z ∈ domain) (t : ℝ) : kernel z t ≠ 0 :=
  fun he => (kernel_pos h t).ne' (congrArg Complex.re he)

private theorem equal_root {f : ℝ → ℂ} (hf : Continuous f) {w : ℂ} (hw : 0 < w.re)
    (he : f 0 = w) (hh : ∀ t, (f t)^2 = w^2) (t : ℝ) : f t = w := by
  have h (s) := sq_eq_sq_iff_eq_or_eq_neg.mp (hh s)
  have hn (s) : (f s).re ≠ 0 := by
    rcases h s with h | h
    · rw [h]; exact hw.ne'
    · rw [h,Complex.neg_re]; exact neg_ne_zero.mpr hw.ne'
  have hp := positive_everywhere (Complex.continuous_re.comp hf) hn (by simpa [he] using hw) t
  exact (h t).resolve_right (fun h' => (not_lt_of_ge hw.le) (neg_pos.mp (by simpa [h'] using hp)))

theorem kernel_T {z : ℂ} (h : z.im ≠ 0) (t : ℝ) :
    kernel (T z) t = Complex.sqrt (1-z) * kernel z (Real.pi/2 - t) := by
  have hz := (cut_nonreal h).1
  have ha := (cut_nonreal (T_im_ne h)).1
  apply (div_eq_iff (kernel_ne hz _)).mp
  apply equal_root ((continuous_kernel ha).div ((continuous_kernel hz).comp (continuous_const.sub continuous_id))
    (fun _ => kernel_ne hz _)) (sqrt_pos hz)
  · simp [kernel,rad]
  intro s
  change (kernel (T z) s / kernel z (Real.pi/2-s))^2 = _
  rw [div_pow,kernel_sq,kernel_sq,inv_div_inv,sqrt_sq,div_eq_iff (Complex.slitPlane_ne_zero (rad_mem ha _))]
  exact (rad_complement (nonreal_ne_one h) s).symm
end
end ZilberPink.Legendre
