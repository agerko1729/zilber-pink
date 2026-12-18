import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Linarith

/-!
# Choosing a lift continuous at one prescribed point

In each noncentral fiber choose a point at less than twice
the distance to that fiber. This need not give a section
continuous on a neighborhood.
-/

namespace ZilberPink

open Filter Metric Set
open scoped Topology

theorem exists_continuousAt_lift {X Y : Type*} [MetricSpace X] [TopologicalSpace Y] [T1Space Y]
    {p : X → Y} (hp : IsOpenQuotientMap p) (x : X) :
    ∃ s : Y → X, s (p x) = x ∧ ContinuousAt s (p x) ∧ Function.RightInverse s p := by
  have he (y : Y) : ∃ z, p z = y ∧ dist x z ≤ 2 * infDist x (p ⁻¹' {y}) := by
    by_cases h : p x = y
    · exact ⟨x, h, by rw [dist_self]; exact mul_nonneg zero_le_two infDist_nonneg⟩
    obtain ⟨z, hz⟩ := hp.surjective y
    have hn : (p ⁻¹' {y}).Nonempty := ⟨z, hz⟩
    have ht : 0 < infDist x (p ⁻¹' {y}) :=
      ((isClosed_singleton.preimage hp.continuous).notMem_iff_infDist_pos hn).mp h
    obtain ⟨u, hu, hd⟩ := (infDist_lt_iff hn).mp (show infDist x (p ⁻¹' {y}) < 2 * infDist x (p ⁻¹' {y}) by linarith)
    exact ⟨u, hu, hd.le⟩
  choose s hs hd using he
  have hc : s (p x) = x := by
    have h := hd (p x)
    rw [infDist_zero_of_mem (show x ∈ p ⁻¹' {p x} from rfl), mul_zero] at h
    exact (dist_eq_zero.mp (le_antisymm h dist_nonneg)).symm
  refine ⟨s, hc, ?_, hs⟩
  rw [ContinuousAt, hc, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hp.isOpenMap.image_mem_nhds (ball_mem_nhds x (half_pos hε))] with y hy
  obtain ⟨z, hz, he⟩ := hy
  have h₁ := infDist_le_dist_of_mem (x := x) (show z ∈ p ⁻¹' {y} from he)
  rw [mem_ball, dist_comm] at hz
  rw [dist_comm]
  linarith [hd y]

end ZilberPink
