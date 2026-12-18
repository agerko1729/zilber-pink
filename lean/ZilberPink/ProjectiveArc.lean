import ZilberPink.AffineArc
import ZilberPink.ZariskiDensity

/-!
# Continuous arcs entering a relative Zariski open

The initial point may lie in the excluded closed set. All other
points lie in the prescribed open and a given classical neighborhood.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n : ℕ} (M : ProjectiveModel X n)
    {Y : Subvariety X} {D : Set X} {x : X} {P : X → Prop}

theorem exists_arc_diff (hD : IsClosed D) (hn : ¬ (Y : Set X) ⊆ D)
    (hx : x ∈ (Y : Set X)) (hw : M.Near x P) :
    ∃ u : ℝ → X, ContinuousOn (M.point ∘ u) (Icc 0 1) ∧ u 0 = x ∧
      ∀ s ∈ Ioc (0 : ℝ) 1, P (u s) ∧ u s ∈ (Y : Set X) ∧ u s ∉ D := by
  obtain ⟨j, hxj, U, hU, hsub⟩ := hw
  have hj : ∃ x ∈ (Y : Set X), M.rep x j ≠ 0 := ⟨x, hx, hxj⟩
  obtain ⟨p, hp, hd⟩ := M.exists_chart_separator hj hD hn
  obtain ⟨v, hv, hv₀, hvs⟩ := PrimeChart.exists_arc_ne (M.chartPrime j Y hj)
    (M.affinePiece_subset j Y hj ⟨x, hx, hxj, rfl⟩) hp
    (Filter.inter_mem hU (M.eventually_affinePiece j Y hj hxj))
  have hchoice (s : ℝ) : ∃ y ∈ (Y : Set X), M.rep y j ≠ 0 ∧
      (s ∈ Icc (0 : ℝ) 1 → M.chart j y = v s) := by
    by_cases hs : s ∈ Ioc (0 : ℝ) 1
    · obtain ⟨⟨_, hrec⟩, hl, _⟩ := hvs s hs
      obtain ⟨y, hy, hyj, he⟩ := hrec hl
      exact ⟨y, hy, hyj, fun _ => he⟩
    refine ⟨x, hx, hxj, fun ht => ?_⟩
    have hzero : s = 0 := le_antisymm (le_of_not_gt fun h => hs ⟨h, ht.2⟩) ht.1
    rw [hzero, hv₀]
  choose u hu huj he using hchoice
  refine ⟨u, ?_, eq_of_chart_eq (huj 0) hxj ((he 0 ⟨le_rfl, zero_le_one⟩).trans hv₀), ?_⟩
  · intro s hs B hB
    have hnear := (M.eventually_point_iff (u s) (· ∈ B)).mp hB
    obtain ⟨W, hW, hmem⟩ := hnear.in_chart (huj s)
    rw [he s hs] at hW
    change ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] s, M.point (u t) ∈ B
    filter_upwards [self_mem_nhdsWithin, (hv s hs).eventually hW] with t ht hwt
    exact hmem _ (huj t) ((he t ht).symm ▸ hwt)
  · intro s hs
    obtain ⟨⟨hmem, _⟩, _, hne⟩ := hvs s hs
    rw [← he s ⟨hs.1.le, hs.2⟩] at hmem hne
    exact ⟨hsub _ (huj s) hmem, hu s, fun h => hne (hd _ h (huj s))⟩

end ZilberPink.Coordinates.ProjectiveModel
