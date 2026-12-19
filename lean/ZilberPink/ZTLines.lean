import ZilberPink.ZTLift
import ZilberPink.ZNCurve

/-!
# Joining nearby points by complex disks

The input neighborhood of the initial point determines one
inner radius, independent of the other endpoint in the chart.
-/

namespace ZilberPink.Coordinates.TraceBound

open Set Filter Metric
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n d : ℕ} {M : ProjectiveModel X n}
    {Y : Type*} [TopologicalSpace Y] {π : Y → M.Points}

theorem local_lines (hs : M.SmoothOfDim d) (hπ : IsLocalHomeomorph π) (y : Y) :
    ∃ T ∈ 𝓝 y, ∀ p ∈ T, ∀ S ∈ 𝓝 p, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ q ∈ T,
      ∃ L : ℂ → Y, L 1 = q ∧ (∀ z, ‖z‖ = δ → L z ∈ S) ∧
        ∀ z, ‖z‖ ≤ 2 → ContinuousAt L z ∧ M.HolomorphicCurveAt (M.value ∘ π ∘ L) z := by
  obtain ⟨A, j, hj, ha⟩ := lift_parameter hs hπ y
  obtain ⟨r, hr, hh⟩ := Metric.mem_nhds_iff.mp (A.gc.and (hj.eventually_nhds.and ha.eventually_analyticAt))
  let T := {p | A.g (A.q p) = p ∧ ‖A.q p‖ < r / 6}
  have hT : T ∈ 𝓝 y := by
    filter_upwards [A.qc, A.to_origin.eventually (ball_mem_nhds 0 (show 0 < r / 6 by positivity))] with x hx ht
    exact ⟨hx.2, by simpa using ht⟩
  refine ⟨T, hT, fun p hp S hS => ?_⟩
  let a := A.q p
  have hp' : ‖a‖ < r / 6 := hp.2
  have hm : a ∈ ball 0 r := by rw [mem_ball, dist_zero_right]; linarith only [hp', hr]
  have ht : Tendsto A.g (𝓝 a) (𝓝 p) := by
    simpa only [a, hp.1] using (hh hm).1.1.tendsto
  obtain ⟨s, hs', hi⟩ := Metric.mem_nhds_iff.mp (ht.eventually hS)
  let δ := min 1 (s / r)
  have hd : 0 < δ := lt_min zero_lt_one (div_pos hs' hr)
  have hδ : δ * r ≤ s := (le_div_iff₀ hr).mp (min_le_right _ _)
  refine ⟨δ, hd, min_le_left _ _, fun q hq => ?_⟩
  let b := A.q q - a
  have hb : ‖b‖ < r / 3 := by
    have h := norm_sub_le (A.q q) a
    change ‖b‖ ≤ _ at h
    linarith only [h, hq.2, hp']
  let f := fun z : ℂ => a + z • b
  have hf (z : ℂ) : AnalyticAt ℂ f z := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  refine ⟨A.g ∘ f, ?_, ?_, fun z hz => ?_⟩
  · simpa only [Function.comp_apply, f, one_smul, b, add_sub_cancel] using hq.1
  · intro z hz
    apply hi
    change dist (a + z • b) a < s
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hz]
    exact (mul_lt_mul_of_pos_left (by linarith only [hb,hr] : ‖b‖ < r) hd).trans_le hδ
  have hz' : f z ∈ ball 0 r := by
    rw [mem_ball, dist_zero_right]
    have h := norm_add_le a (z • b)
    rw [norm_smul] at h
    exact h.trans_lt (by linarith only [hp', hb, hr, mul_le_mul_of_nonneg_right hz (norm_nonneg b)])
  obtain ⟨⟨hc, _⟩, hi, hg⟩ := hh hz'
  exact ⟨hc.comp (hf _).continuousAt, j, (hf _).continuousAt.eventually hi, hg.comp (hf _)⟩

end ZilberPink.Coordinates.TraceBound
