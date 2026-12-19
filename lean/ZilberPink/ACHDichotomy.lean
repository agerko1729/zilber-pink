import ZilberPink.ACHZeroBound

/-!
# Isolation of zeros at a puncture

A holomorphic scalar divided by a local weight of the indicated
sign has a zero dichotomy if its growth is slower than a simple pole.
-/

namespace ZilberPink.Coordinates.WeightedDisk

open Set Filter Metric
open scoped Topology

variable {q : ℂ → ℝ}

theorem zero_dichotomy (h : ∀ᶠ t in 𝓝[≠] (0:ℂ), Test q t)
    (hb : Tendsto (fun t => q t * ‖t‖) (𝓝[≠] 0) (𝓝 0)) :
    (∀ᶠ t in 𝓝[≠] (0:ℂ), q t = 0) ∨ (∀ᶠ t in 𝓝[≠] (0:ℂ), q t ≠ 0) := by
  have h₀ : ContinuousAt (fun t => q t * ‖t‖) 0 := by
    rw [continuousAt_iff_punctured_nhds]
    simpa only [norm_zero,mul_zero] using hb
  obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  let R := δ / 6
  have hR : 0 < R := by unfold R; positivity
  have hu (t : ℂ) (ht : t ≠ 0) (hr : ‖t‖ ≤ 5 * R) : Test q t := by
    have hh : ‖t‖ < δ := by unfold R at hr; linarith
    exact hδ' (by simpa using hh) ht
  have hsmall : ∀ᶠ t in 𝓝[≠] (0:ℂ), t ≠ 0 ∧ ‖t‖ ≤ R := by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (closedBall_mem_nhds 0 hR)] with t ht hu'
    exact ⟨ht,by simpa using hu'⟩
  let A := {t : ℂ | t ≠ 0 ∧ q t = 0 ∧ ‖t‖ ≤ R}
  by_cases hf : A.Finite
  · right
    have hn : (0:ℂ) ∉ A := fun ht => ht.1 rfl
    filter_upwards [hsmall,nhdsWithin_le_nhds (hf.isClosed.isOpen_compl.mem_nhds hn)] with t ht ht' hz
    exact ht' ⟨ht.1,hz,ht.2⟩
  have hc : ContinuousOn (fun t => q t * ‖t‖) (closedBall 0 (5*R)) := by
    intro t ht
    by_cases he : t = 0
    · subst t; exact h₀.continuousWithinAt
    exact ((hu t he (by simpa using ht)).continuous.mul continuousAt_id.norm).continuousWithinAt
  obtain ⟨w,_,hw⟩ := (isCompact_closedBall 0 (5*R)).exists_isMaxOn ⟨0,mem_closedBall_self (by positivity)⟩ hc
  left
  filter_upwards [hsmall] with t ht
  by_contra he
  have hp := lt_of_le_of_ne (hu t ht.1 (by linarith [ht.2])).nonneg (Ne.symm he)
  have hp' := mul_pos hp (norm_pos_iff.mpr ht.1)
  obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually
    (eventually_gt_atTop (q w * ‖w‖ / (q t * ‖t‖)))).exists
  obtain ⟨S,hS,hs⟩ := Set.Infinite.exists_subset_card_eq hf n
  obtain ⟨y,hy,hy'⟩ := zero_bound (fun _ he' => hS he') h₀ hu ht.1 ht.2 hp
  rw [hs] at hy'
  have hh := hy'.trans (hw (show y ∈ closedBall 0 (5*R) by simpa using hy.le))
  exact ((div_lt_iff₀ hp').mp hn).not_ge (by rwa [mul_comm])

end ZilberPink.Coordinates.WeightedDisk
