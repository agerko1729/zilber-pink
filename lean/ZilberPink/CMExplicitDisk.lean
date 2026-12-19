import ZilberPink.CMExplicitCayley
import ZilberPink.CMExplicitInvariant
import Mathlib.Analysis.Complex.Schwarz

/-!
# Schwarz's lemma in the cut Legendre parameter plane
-/

namespace ZilberPink.Legendre.CM

open Function Complex
noncomputable section

private def parameter (s : ℂ) := 1/2+s/(1+s^2)

private theorem denom {s : ℂ} (hs : ‖s‖ < 1) : 1+s^2 ≠ 0 := by
  intro he
  have ht : s^2 = -1 := by linear_combination he
  have hh := congrArg norm ht
  rw [norm_pow,norm_neg,norm_one] at hh
  nlinarith only [hs,hh,norm_nonneg s]

private theorem parameter_mem {s : ℂ} (hs : ‖s‖ < 1) : parameter s ∈ cut := by
  let t := s/(1+s^2)
  change 1/2+t ∈ cut
  rw [mem_cut]
  by_cases ht : t.im = 0
  swap
  · right
    simpa using ht
  left
  have hh : s.re^2+s.im^2 < 1 := by
    have h₀ : ‖s‖^2 < 1 := by nlinarith only [hs,norm_nonneg s]
    rw [Complex.sq_norm,normSq_apply] at h₀
    linarith only [h₀]
  have he : t*(1+s^2) = s := div_mul_cancel₀ _ (denom hs)
  have hi := congrArg im he
  have hr := congrArg re he
  simp only [pow_two,Complex.mul_im,Complex.mul_re,add_re,add_im,one_im,one_re,ht,zero_mul,
    zero_add,add_zero,sub_zero] at hi hr
  have hu : s.im*(1-s.re^2-s.im^2) = 0 := by
    linear_combination 2*s.im*s.re*hr - (1+s.re^2-s.im^2)*hi
  have hv := (mul_eq_zero.mp hu).resolve_right (by linarith only [hh] : 1-s.re^2-s.im^2 ≠ 0)
  rw [hv,zero_mul,sub_zero] at hr
  have h₁ : 0 < 1+s.re := by nlinarith only [hh,sq_nonneg s.im]
  have h₂ : 0 < 1-s.re := by nlinarith only [hh,sq_nonneg s.im]
  rw [add_re,show (1/2:ℂ).re = 1/2 by norm_num]
  have hp : 0 < 1+s.re^2 := by positivity
  constructor
  · apply pos_of_mul_pos_left _ hp.le
    linarith only [sq_pos_of_pos h₁,hr]
  apply sub_pos.mp
  apply pos_of_mul_pos_left _ hp.le
  linarith only [sq_pos_of_pos h₂,hr]

private theorem schwarz {s : ℂ} (hs : ‖s‖ < 1) : ‖disk (tau (parameter s))‖ ≤ ‖s‖ := by
  let F := disk ∘ tau ∘ parameter
  have ha : DifferentiableOn ℂ F (Metric.ball 0 1) := by
    intro t ht
    have h := mem_ball_zero_iff.mp ht
    have hd := parameter_mem h
    have hp : AnalyticAt ℂ parameter t :=
      analyticAt_const.add (analyticAt_id.div (analyticAt_const.add (analyticAt_id.pow 2)) (denom h))
    exact ((analytic_disk (tau_upper hd.1 hd.2)).comp (f := tau ∘ parameter)
      ((analytic_tau hd).comp hp)).differentiableAt.differentiableWithinAt
  apply Complex.norm_le_norm_of_mapsTo_ball ha _ _ hs
  · intro t ht
    have hd := parameter_mem (mem_ball_zero_iff.mp ht)
    exact mem_closedBall_zero_iff.mpr (norm_disk (tau_upper hd.1 hd.2))
  change disk (tau (parameter 0)) = 0
  rw [show parameter 0 = 1/2 by simp [parameter],tau_half,disk,sub_self,zero_div]

theorem disk_tau_bound {t : ℂ} (ht : ‖t‖ ≤ 41/100) :
    (1+t)/2 ∈ cut ∧ ‖disk (tau ((1+t)/2))‖ ≤ (10/19)*‖t‖ := by
  let w := Complex.sqrt (1-t^2)
  have hw : w^2 = 1-t^2 := sqrt_sq _
  have hr : 9/10 ≤ w.re := by
    have he := congrArg re hw
    rw [pow_two,Complex.mul_re,sub_re,one_re] at he
    have hm := re_le_norm (t^2)
    rw [norm_pow] at hm
    have hn : 0 ≤ w.re := by
      unfold w
      rw [Complex.sqrt,Complex.cpow_inv_two_re]
      exact Real.sqrt_nonneg _
    nlinarith only [he,hm,hn,sq_nonneg w.im,pow_le_pow_left₀ (norm_nonneg t) ht 2]
  have hd : 19/10 ≤ ‖1+w‖ := by
    have h := re_le_norm (1+w)
    rw [add_re,one_re] at h
    linarith only [hr,h]
  have hp : 0 < ‖1+w‖ := by linarith only [hd]
  let s := t/(1+w)
  have hu : ‖s‖ ≤ (10/19)*‖t‖ := by
    unfold s
    rw [norm_div,div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_left hd (norm_nonneg t)]
  have hs : ‖s‖ < 1 := by linarith only [ht,hu]
  have he : parameter s = (1+t)/2 := by
    unfold parameter
    have hh : s/(1+s^2) = t/2 := by
      apply (div_eq_iff (denom hs)).mpr
      unfold s
      field_simp [norm_pos_iff.mp hp]
      linear_combination -t*hw
    rw [hh]
    ring
  rw [← he]
  exact ⟨parameter_mem hs,(schwarz hs).trans hu⟩

end
end ZilberPink.Legendre.CM
