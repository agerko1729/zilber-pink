import ZilberPink.MotionCuspScale
import ZilberPink.MotionCuspRadial

/-!
# A summable majorant for the area density

In logarithmic radius use a constant on the middle band
and integrable tails of order two at both ends.
-/

namespace ZilberPink.Energy.Cutoff.CuspScale

open Metric Set MeasureTheory

noncomputable section

variable {P : Finset ℂ} (B : CuspScale P)

def window (v : ℝ) : ℝ :=
  logTail (Real.log B.ε) v + logTail (Real.log B.R) v + logPlateau (Real.log B.ε) (Real.log (2*B.R)) v

theorem window_nonneg (v : ℝ) : 0 ≤ B.window v :=
  add_nonneg (add_nonneg (logTail_nonneg _ _) (logTail_nonneg _ _)) (logPlateau_nonneg _ _ _)

theorem window_integral : Integrable B.window ∧
    (∫ v, B.window v) = 10 * Real.pi + Real.log (2*B.R) - Real.log B.ε := by
  obtain ⟨ha,he⟩ := logTail_integral (Real.log B.ε)
  obtain ⟨hb,hf⟩ := logTail_integral (Real.log B.R)
  obtain ⟨hc,hg⟩ := logPlateau_integral (Real.log_le_log B.ε_pos
    (show B.ε ≤ 2*B.R by linarith [B.le_radius,B.R_pos]))
  refine ⟨(ha.add hb).add hc,?_⟩
  unfold window
  have hab : Integrable (fun v => logTail (Real.log B.ε) v + logTail (Real.log B.R) v) := ha.add hb
  rw [integral_add hab hc,integral_add ha hb,he,hf,hg]
  ring

private theorem tail_le {ρ r a : ℝ} (hn : 0 ≤ ρ) (hr : 0 < r)
    (hb : ρ * r ≤ 2) (hl : |Real.log r - a| * (ρ*r) ≤ 1) :
    ρ^2 ≤ logTail a (Real.log r) / r^2 := by
  rw [le_div_iff₀ (sq_pos_of_pos hr),logTail,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  have h := pow_le_pow_left₀ (show 0 ≤ |Real.log r - a| * (ρ*r) by positivity) hl 2
  rw [mul_pow,sq_abs] at h
  nlinarith only [h,pow_le_pow_left₀ (mul_nonneg hn hr.le) hb 2]

private theorem inner_majorant {x p : ℂ} (hx : x ∉ P) (hp : p ∈ P)
    (hd : infDist x (P : Set ℂ) = dist x p) (hR : ‖x‖ ≤ B.R) :
    B.density x ^ 2 ≤ logRadial B.window (x-p) := by
  let r := dist x p
  change infDist x (P : Set ℂ) = r at hd
  have hr : 0 < r := hd ▸ B.distance_pos hx
  have hn := B.density_nonneg x
  have hb : B.density x * r ≤ 1 := by
    rw [density,inv_mul_le_iff₀ (B.speed_pos hx),mul_one]
    exact hd ▸ B.distance_le x
  rw [logRadial,← dist_eq_norm]
  change B.density x ^ 2 ≤ B.window (Real.log r) / r^2
  by_cases h : r < B.ε
  · have hh := B.inner_bound hp hr h
    have hl := Real.log_pos ((one_lt_div hr).mpr h)
    have hl' : |Real.log r - Real.log B.ε| * (B.density x*r) ≤ 1 := by
      rw [abs_sub_comm,← Real.log_div B.ε_pos.ne' hr.ne',abs_of_pos hl]
      have ht := (le_div_iff₀ (mul_pos hl hr)).mp hh
      linarith
    refine (tail_le hn hr (hb.trans (by norm_num)) hl').trans ?_
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact (le_add_of_nonneg_right (logTail_nonneg _ _)).trans (le_add_of_nonneg_right (logPlateau_nonneg _ _ _))
  have hr' : r ≤ 2*B.R := by
    have hv := norm_sub_le x p
    rw [← dist_eq_norm] at hv
    linarith [B.bound p hp,B.R_pos]
  have hc : Real.log r ∈ Icc (Real.log B.ε) (Real.log (2*B.R)) :=
    ⟨Real.log_le_log B.ε_pos (not_lt.mp h),Real.log_le_log hr hr'⟩
  rw [le_div_iff₀ (sq_pos_of_pos hr),window,logPlateau,indicator_of_mem hc]
  nlinarith only [pow_le_pow_left₀ (mul_nonneg hn hr.le) hb 2,logTail_nonneg (Real.log B.ε) (Real.log r),
    logTail_nonneg (Real.log B.R) (Real.log r)]

private theorem outer_majorant {x : ℂ} (hx : x ∉ P) (hR : B.R < ‖x‖) :
    B.density x ^ 2 ≤ logRadial B.window x := by
  have hr := B.R_pos.trans hR
  have hb : B.density x * ‖x‖ ≤ 2 := by
    rw [density,inv_mul_le_iff₀ (B.speed_pos hx)]
    obtain ⟨p,hp,hd⟩ := P.finite_toSet.isCompact.exists_infDist_eq_dist B.nonempty x
    have hv := norm_sub_norm_le x p
    rw [← dist_eq_norm,← hd] at hv
    linarith [B.bound p hp,B.distance_le x]
  have hh := B.outer_bound hR
  have hl := Real.log_pos ((one_lt_div B.R_pos).mpr hR)
  have hl' : |Real.log ‖x‖ - Real.log B.R| * (B.density x*‖x‖) ≤ 1 := by
    rw [← Real.log_div hr.ne' B.R_pos.ne',abs_of_pos hl]
    have ht := (le_div_iff₀ (mul_pos hl hr)).mp hh
    linarith
  refine (tail_le (B.density_nonneg x) hr hb hl').trans ?_
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact (le_add_of_nonneg_left (logTail_nonneg _ _)).trans (le_add_of_nonneg_right (logPlateau_nonneg _ _ _))

theorem density_sq_le (x : ℂ) :
    B.density x ^ 2 ≤ logRadial B.window x + ∑ p ∈ P, logRadial B.window (x-p) := by
  have hn (z) : 0 ≤ logRadial B.window z := div_nonneg (B.window_nonneg _) (sq_nonneg _)
  have hs : 0 ≤ ∑ p ∈ P, logRadial B.window (x-p) := Finset.sum_nonneg (fun p _ => hn (x-p))
  by_cases hx : x ∈ P
  · rw [B.density_zero hx,zero_pow (by norm_num)]
    exact add_nonneg (hn x) hs
  by_cases hR : B.R < ‖x‖
  · exact (B.outer_majorant hx hR).trans (le_add_of_nonneg_right hs)
  obtain ⟨p,hp,hd⟩ := P.finite_toSet.isCompact.exists_infDist_eq_dist B.nonempty x
  have hv : logRadial B.window (x-p) ≤ ∑ q ∈ P, logRadial B.window (x-q) :=
    Finset.single_le_sum (fun q _ => hn (x-q)) hp
  exact (B.inner_majorant hx hp hd (not_lt.mp hR)).trans (hv.trans (le_add_of_nonneg_left (hn x)))

end
end ZilberPink.Energy.Cutoff.CuspScale
