import ZilberPink.SchottkySecant

/-!
# Test disks in a punctured neighborhood

The derivative at the center has magnitude twice the
distance to the puncture times the logarithm of the
ratio of the radius to that distance.
-/

namespace ZilberPink.Schottky

open Metric Set

private theorem one_add_ne_zero {z : ℂ} (hz : ‖z‖ < 1) : 1+z ≠ 0 := by
  intro h
  have he : z = -1 := by linear_combination h
  simp [he] at hz

private theorem disk_to_half_plane {z : ℂ} (hz : ‖z‖ < 1) : (2*z / (1+z)).re < 1 := by
  have hp := Complex.normSq_pos.mpr (one_add_ne_zero hz)
  have h : Complex.normSq z < 1 := by
    rw [← Complex.sq_norm]
    nlinarith [norm_nonneg z]
  rw [Complex.div_re,← add_div,div_lt_iff₀ hp,one_mul]
  rw [Complex.normSq_apply] at h ⊢
  norm_num [Complex.mul_re,Complex.mul_im]
  nlinarith

theorem exists_punctured_disk {a t : ℂ} {R : ℝ} (ht : t ∈ ball a R) (h₀ : t ≠ a) :
    ∃ T : ℂ → ℂ, T 0 = t ∧ MapsTo T (ball 0 1) (ball a R \ {a}) ∧
      DifferentiableOn ℂ T (ball 0 1) ∧
      HasDerivAt T ((t-a) * ↑(2 * Real.log (R / ‖t-a‖))) 0 := by
  let L := Real.log (R / ‖t-a‖)
  have hr : ‖t-a‖ < R := by simpa only [mem_ball,dist_eq_norm] using ht
  have hn : 0 < ‖t-a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h₀)
  have hs : 1 < R / ‖t-a‖ := (lt_div_iff₀ hn).mpr (by simpa using hr)
  have hL : 0 < L := Real.log_pos hs
  let b := fun z : ℂ => 2*z / (1+z)
  let T := fun z : ℂ => a + (t-a) * Complex.exp ((L:ℂ) * b z)
  have hb (z : ℂ) (hz : z ∈ ball (0:ℂ) 1) : HasDerivAt b (2 / (1+z)^2) z := by
    refine (((hasDerivAt_id' z).const_mul 2).div ((hasDerivAt_id' z).const_add 1)
      (one_add_ne_zero (mem_ball_zero_iff.mp hz))).congr_deriv ?_
    ring
  have hT (z : ℂ) (hz : z ∈ ball (0:ℂ) 1) := ((((hb z hz).const_mul (L:ℂ)).cexp).const_mul (t-a)).const_add a
  refine ⟨T,by simp [T,b],?_,fun z hz => (hT z hz).differentiableAt.differentiableWithinAt,?_⟩
  · intro z hz
    have he : T z - a = (t-a) * Complex.exp ((L:ℂ) * b z) := by simp [T]
    have hu : ((L:ℂ) * b z).re < L := by
      rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      exact mul_lt_of_lt_one_right hL (disk_to_half_plane (mem_ball_zero_iff.mp hz))
    constructor
    · rw [mem_ball,dist_eq_norm,he,norm_mul,Complex.norm_exp]
      refine (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hu) hn).trans_eq ?_
      rw [show Real.exp L = R / ‖t-a‖ from Real.exp_log (zero_lt_one.trans hs),mul_div_cancel₀ _ hn.ne']
    · change T z ≠ a
      rw [← sub_ne_zero,he]
      exact mul_ne_zero (sub_ne_zero.mpr h₀) (Complex.exp_ne_zero _)
  · apply (hT 0 (mem_ball_self zero_lt_one)).congr_deriv
    simp only [b,mul_zero,add_zero,Complex.exp_zero,one_pow,div_one,one_mul,Complex.ofReal_mul]
    change (t-a) * ((L:ℂ) * 2) = (t-a) * (2 * (L:ℂ))
    ring

end ZilberPink.Schottky
