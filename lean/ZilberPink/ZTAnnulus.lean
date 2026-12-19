import ZilberPink.ZMHarmonic

/-!
# Transfer of a negative upper bound along a complex line

The outer circle has radius two. On a smaller circle
of radius δ the bound is −c. A single rational barrier
transfers the bound to the point one.
-/

namespace ZilberPink.Coordinates.PuncturedLine

open Set Filter Metric
open scoped Topology

theorem transfer_to_one {u : ℂ → ℝ} {c δ : ℝ} (hc : 0 < c) (hd : 0 < δ) (hu : δ ≤ 1)
    (hf : ∀ z, ‖z‖ ≤ 2 → ContinuousAt u z ∧ MaximumGerm u z)
    (h₁ : ∀ z, ‖z‖ = δ → u z ≤ -c) (h₂ : ∀ z, ‖z‖ = 2 → u z ≤ 0) :
    u 1 ≤ -(c * δ / 2) := by
  let K := closedBall (0 : ℂ) 2 ∩ {z : ℂ | δ ≤ ‖z‖}
  have hK : IsCompact K :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have hz : 0 ∉ K := fun h => hd.not_ge (by simpa using h.2)
  have h₃ (z : ℂ) (h : z ∈ K) : ‖z‖ ≤ 2 := by simpa only [mem_closedBall, dist_zero_right] using h.1
  let b := fun z : ℂ => (↑(c * δ) : ℂ) / z
  have hb (z : ℂ) (h : z ∈ K) : AnalyticAt ℂ b z :=
    analyticAt_const.div analyticAt_id (fun he => hz (he ▸ h))
  let f := fun z => u z + (b z).re
  have hcon : ContinuousOn f K := fun z h =>
    ((hf z (h₃ z h)).1.add (Complex.continuous_re.continuousAt.comp (hb z h).continuousAt)).continuousWithinAt
  have hp : (1 : ℂ) ∈ K := ⟨by simp, by simpa using hu⟩
  obtain ⟨z, hx, hn, he⟩ := max_on_boundary hK hz hcon (fun y h => (hf y (h₃ y h)).2 b (hb y h)) hp
  have hj : ‖z‖ = δ ∨ ‖z‖ = 2 := by
    by_contra! hh
    apply hn
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [continuousAt_const.eventually_lt continuous_norm.continuousAt
      (lt_of_le_of_ne hx.2 hh.1.symm), continuous_norm.continuousAt.eventually_lt continuousAt_const
      (lt_of_le_of_ne (h₃ z hx) hh.2)] with t ht ht'
    exact ⟨by simpa using ht'.le, ht.le⟩
  have ht : (b z).re ≤ c * δ / ‖z‖ := by
    refine (Complex.re_le_norm _).trans_eq ?_
    simp only [b, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos hc hd)]
  change u 1 + (b 1).re ≤ u z + (b z).re at he
  have hval : (b 1).re = c * δ := by simp only [b, div_one, Complex.ofReal_re]
  rw [hval] at he
  rcases hj with ha | ha
  · rw [ha, mul_div_cancel_right₀ _ hd.ne'] at ht
    linarith only [he, ht, h₁ z ha, mul_pos hc hd]
  rw [ha] at ht
  linarith only [he, ht, h₂ z ha]

end ZilberPink.Coordinates.PuncturedLine
