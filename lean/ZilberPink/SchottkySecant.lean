import ZilberPink.Schottky

/-!
# Infinitesimal estimates for a motion of three points

Apply the disk estimate to a ratio of puncture differences.
This compares the two secants of the velocity field through
one puncture in terms of their relative scales.
-/

namespace ZilberPink.Schottky

open Metric Set

variable {a : ℂ} {r : ℝ} {f g h : ℂ → ℂ}

theorem norm_deriv_le_ball (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball a r))
    (h₀ : ∀ z ∈ ball a r, f z ≠ 0) (h₁ : ∀ z ∈ ball a r, f z ≠ 1) :
    ‖deriv f a‖ ≤ (16000 / r) * ‖f a‖ * (1 + |Real.log ‖f a‖|) := by
  let T : ℂ → ℂ := fun z => a + (r:ℂ)*z
  have ht (z) : HasDerivAt T (r:ℂ) z := by
    simpa [T] using ((hasDerivAt_id' z).const_mul (r:ℂ)).const_add a
  have he : T 0 = a := by simp [T]
  have hm : MapsTo T (ball 0 1) (ball a r) := by
    intro z hz
    rw [mem_ball,dist_eq_norm,show T z - a = (r:ℂ)*z by simp [T],norm_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
    exact mul_lt_of_lt_one_right hr (mem_ball_zero_iff.mp hz)
  have hF := hf.comp (fun z _ => (ht z).differentiableAt.differentiableWithinAt) hm
  have hb := norm_deriv_le hF (fun z hz => h₀ _ (hm hz)) (fun z hz => h₁ _ (hm hz))
  have hd := ((hf.differentiableAt (isOpen_ball.mem_nhds (hm (mem_ball_self zero_lt_one)))).hasDerivAt.comp 0 (ht 0)).deriv
  rw [hd,Function.comp_apply,he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr] at hb
  convert (le_div_iff₀ hr).mpr hb using 1
  ring

theorem norm_logDeriv_sub_le (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball a r))
    (hg : DifferentiableOn ℂ g (ball a r))
    (h₀ : ∀ z ∈ ball a r, f z ≠ 0) (h₁ : ∀ z ∈ ball a r, g z ≠ 0)
    (hne : ∀ z ∈ ball a r, f z ≠ g z) :
    ‖deriv f a / f a - deriv g a / g a‖ ≤ (16000 / r) * (1 + |Real.log ‖f a‖ - Real.log ‖g a‖|) := by
  have ha := mem_ball_self (x := a) hr
  have hn := ball_mem_nhds a hr
  have ht := norm_deriv_le_ball hr (hf.div hg h₁)
    (fun z hz => div_ne_zero (h₀ z hz) (h₁ z hz))
    (fun z hz h => hne z hz ((div_eq_one_iff_eq (h₁ z hz)).mp h))
  have he : deriv (f / g) a = f a / g a * (deriv f a / f a - deriv g a / g a) := by
    rw [((hf.differentiableAt hn).hasDerivAt.div (hg.differentiableAt hn).hasDerivAt (h₁ a ha)).deriv]
    field_simp [h₀ a ha,h₁ a ha]
  have hlog : Real.log ‖f a / g a‖ = Real.log ‖f a‖ - Real.log ‖g a‖ := by
    rw [norm_div,Real.log_div (norm_ne_zero_iff.mpr (h₀ a ha)) (norm_ne_zero_iff.mpr (h₁ a ha))]
  rw [he,Pi.div_apply,norm_mul,hlog] at ht
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr (div_ne_zero (h₀ a ha) (h₁ a ha)))
  exact ht.trans_eq (by ring)

theorem norm_secant_sub_le (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (ball a r)) (hg : DifferentiableOn ℂ g (ball a r))
    (hh : DifferentiableOn ℂ h (ball a r))
    (hfg : ∀ z ∈ ball a r, f z ≠ g z) (hhg : ∀ z ∈ ball a r, h z ≠ g z)
    (hfh : ∀ z ∈ ball a r, f z ≠ h z) :
    ‖(deriv f a - deriv g a) / (f a - g a) - (deriv h a - deriv g a) / (h a - g a)‖ ≤
      (16000 / r) * (1 + |Real.log ‖f a - g a‖ - Real.log ‖h a - g a‖|) := by
  have ht := norm_logDeriv_sub_le hr (hf.sub hg) (hh.sub hg)
    (fun z hz => sub_ne_zero.mpr (hfg z hz)) (fun z hz => sub_ne_zero.mpr (hhg z hz))
    (fun z hz he => hfh z hz (sub_left_inj.mp he))
  have hn := ball_mem_nhds a hr
  simpa only [deriv_sub (hf.differentiableAt hn) (hg.differentiableAt hn),
    deriv_sub (hh.differentiableAt hn) (hg.differentiableAt hn),Pi.sub_apply] using ht

end ZilberPink.Schottky
