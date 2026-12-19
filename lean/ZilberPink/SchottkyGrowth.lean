import ZilberPink.SchottkyLog
import Mathlib.Analysis.Complex.Schwarz

/-!
# Disk maps omitting a nearby value in every direction

Maximize the derivative times the distance to the boundary
of a smaller disk. On a disk about the maximizer the
derivative has a fixed bound. Apply Schwarz's estimate to a
square root centered at a nearby omitted value.
-/

namespace ZilberPink.Schottky

open Metric Set Filter
open scoped Topology

variable {f : ℂ → ℂ} {D : ℝ}

private theorem sqrt_estimate {a b : ℂ} {r M : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (ball a r)) (hb : ∀ z ∈ ball a r, f z ≠ b)
    (hd : ‖f a - b‖ ≤ D) (he : ∀ z ∈ ball a r, ‖f z - f a‖ ≤ M) :
    r * ‖deriv f a‖ ≤ 4 * Real.sqrt D * Real.sqrt (M + D) := by
  obtain ⟨g,hg,heq⟩ := exists_sqrt hr (hf.sub_const b) (fun z hz => sub_ne_zero.mpr (hb z hz))
  have hs (z) (hz : z ∈ ball a r) : ‖g z‖^2 = ‖f z - b‖ := by rw [← norm_pow,heq z hz]
  have h₀ : ‖g a‖ ≤ Real.sqrt D := Real.le_sqrt_of_sq_le ((hs a (mem_ball_self hr)).le.trans hd)
  have hu (z) (hz : z ∈ ball a r) : ‖g z‖ ≤ Real.sqrt (M+D) := by
    apply Real.le_sqrt_of_sq_le
    rw [hs z hz,← sub_add_sub_cancel (f z) (f a) b]
    exact (norm_add_le _ _).trans (add_le_add (he z hz) hd)
  have hw : MapsTo g (ball a r) (closedBall (g a) (2 * Real.sqrt (M+D))) := by
    intro z hz
    rw [mem_closedBall,dist_eq_norm,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hu z hz) (hu a (mem_ball_self hr)))
  have ht := (le_div_iff₀ hr).mp (Complex.norm_deriv_le_div_of_mapsTo_ball hg hw hr)
  have hh : (fun z => f z - b) =ᶠ[𝓝 a] fun z => g z ^ 2 :=
    Filter.Eventually.mono (ball_mem_nhds a hr) fun z hz => (heq z hz).symm
  have ha := (hg.differentiableAt (ball_mem_nhds a hr)).hasDerivAt
  have hk := ((hf.differentiableAt (ball_mem_nhds a hr)).hasDerivAt.sub_const b).unique
    ((ha.pow 2).congr_of_eventuallyEq hh)
  have hd' : ‖deriv f a‖ = 2 * ‖g a‖ * ‖deriv g a‖ := by rw [hk]; norm_num [norm_mul]
  calc
    _ = 2 * ‖g a‖ * (‖deriv g a‖ * r) := by rw [hd']; ring
    _ ≤ 2 * Real.sqrt D * (2 * Real.sqrt (M+D)) :=
      mul_le_mul (by gcongr) ht (by positivity) (by positivity)
    _ = _ := by ring

theorem deriv_of_omitted (hf : DifferentiableOn ℂ f (ball 0 1)) (hD : 0 < D)
    (ho : ∀ u : ℂ, ∃ b : ℂ, ‖u-b‖ ≤ D ∧ ∀ z ∈ ball (0:ℂ) 1, f z ≠ b) :
    ‖deriv f 0‖ ≤ 130 * D := by
  by_cases h₀ : deriv f 0 = 0
  · rw [h₀,norm_zero]; positivity
  let K := closedBall (0:ℂ) (1/2)
  let H := fun z : ℂ => (1/2 - ‖z‖) * ‖deriv f z‖
  have hK : K ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
  have hz : (0:ℂ) ∈ K := mem_closedBall_self (by norm_num)
  have hc : ContinuousOn H K := (continuous_const.sub continuous_norm).continuousOn.mul
    (((hf.deriv isOpen_ball).continuousOn.mono hK).norm)
  obtain ⟨a,ha,hmax⟩ := (isCompact_closedBall _ _).exists_isMaxOn ⟨0,hz⟩ hc
  let M := H a
  have hh : (1/2) * ‖deriv f 0‖ ≤ M := by simpa [H,M] using hmax hz
  have hM : 0 < M := lt_of_lt_of_le (mul_pos (by norm_num) (norm_pos_iff.mpr h₀)) hh
  let r := (1/2 - ‖a‖) / 2
  have hr : 0 < r := half_pos (pos_of_mul_pos_left hM (norm_nonneg _))
  have he (t) (ht : t ∈ ball a r) : ‖t‖ + r ≤ 1/2 := by
    rw [mem_ball,dist_eq_norm] at ht
    have ht' := norm_sub_norm_le t a
    unfold r at ht ⊢
    linarith
  have hU : ball a r ⊆ K := fun t ht => mem_closedBall_zero_iff.mpr (by linarith [he t ht])
  have hd (t) (ht : t ∈ ball a r) : ‖deriv f t‖ ≤ M/r := by
    rw [le_div_iff₀ hr,mul_comm]
    exact (mul_le_mul_of_nonneg_right (show r ≤ 1/2 - ‖t‖ by linarith [he t ht]) (norm_nonneg _)).trans (hmax (hU ht))
  have hF := hf.mono (hU.trans hK)
  have hb (t) (ht : t ∈ ball a r) : ‖f t - f a‖ ≤ M := by
    have hv := (convex_ball a r).norm_image_sub_le_of_norm_deriv_le
      (fun x hx => hF.differentiableAt (isOpen_ball.mem_nhds hx)) hd (mem_ball_self hr) ht
    rw [mem_ball,dist_eq_norm] at ht
    exact hv.trans ((mul_le_mul_of_nonneg_left ht.le (div_nonneg hM.le hr.le)).trans_eq (div_mul_cancel₀ _ hr.ne'))
  obtain ⟨b,h₁,h₂⟩ := ho (f a)
  have h' := sqrt_estimate hr hF (fun t ht => h₂ t (hK (hU ht))) h₁ hb
  have hm : M ≤ 8 * Real.sqrt D * Real.sqrt (M+D) := by
    have ht : M = 2 * (r * ‖deriv f a‖) := by unfold M H r; ring
    linarith
  have hm' := pow_le_pow_left₀ hM.le hm 2
  rw [mul_pow (8 * Real.sqrt D),mul_pow 8,Real.sq_sqrt hD.le,Real.sq_sqrt (add_nonneg hM.le hD.le)] at hm'
  have hsmall : M ≤ 65 * D := by
    by_contra! h
    nlinarith only [hm',mul_pos (sub_pos.mpr h) hD,sq_nonneg (M-65*D),sq_nonneg D]
  linarith

end ZilberPink.Schottky
