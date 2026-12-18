import Mathlib.Topology.Compactness.Lindelof
import ZilberPink.ComplexPoints

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set TopologicalSpace
open scoped Topology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {d n m : ℕ}

instance pointsSecondCountable (M : ProjectiveModel X n) : SecondCountableTopology M.Points := by
  let W (j : Fin n) (U : Set (Vec n)) :=
    {z : M.Points | M.rep (M.value z) j ≠ 0 ∧ M.chart j (M.value z) ∈ U}
  let B := ⋃ j, W j '' countableBasis (Vec n)
  have hc : B.Countable := countable_iUnion fun j => (countable_countableBasis _).image (W j)
  have hb : IsTopologicalBasis B := by
    apply isTopologicalBasis_of_isOpen_of_nhds
    · intro O hO
      obtain ⟨j, U, hU, rfl⟩ := mem_iUnion.mp hO
      refine (M.isOpen_points_iff _).mpr fun x hx => ?_
      exact ⟨j, hx.1, U, (isOpen_of_mem_countableBasis hU).mem_nhds hx.2,
        fun _ hy hv => ⟨hy, hv⟩⟩
    · intro z O hz ho
      obtain ⟨j, hj, U, hU, hr⟩ := (M.isOpen_points_iff O).mp ho (M.value z) hz
      obtain ⟨V, hV, hzV, hVU⟩ := (isBasis_countableBasis (Vec n)).mem_nhds_iff.mp hU
      exact ⟨W j V, mem_iUnion.mpr ⟨j, V, hV, rfl⟩, ⟨hj, hzV⟩,
        fun y hy => hr (M.value y) hy.1 (hVU hy.2)⟩
  exact hb.secondCountableTopology hc

variable {M : ProjectiveModel X n} {N : ProjectiveModel Y m} {f : Y → X}

private theorem exists_source_chart (hs : N.SmoothOfDim d) (hf : N.PreservesPlots M f)
    (j : Fin n) {y : Y} (hy : M.rep (f y) j ≠ 0) :
    ∃ c : (Vec d → Y) × Set (Vec d), N.Near y (· ∈ c.1 '' c.2) ∧
      IsOpen c.2 ∧ AnalyticOnNhd ℂ (M.chart j ∘ f ∘ c.1) c.2 ∧
      ∀ t ∈ c.2, N.Plot (fun s => c.1 (t + s)) ∧ M.rep (f (c.1 t)) j ≠ 0 := by
  obtain ⟨L⟩ := hs.exists_local_plot y
  have h := hf L.plot
  have hj : M.rep ((f ∘ L.g) 0) j ≠ 0 := by simpa only [Function.comp_apply, L.center] using hy
  have ha := (h.analytic_chart hj).eventually_analyticAt
  have hp : ∀ᶠ t in 𝓝 (0 : Vec d), M.rep (f (L.g t)) j ≠ 0 :=
    h.eventually_of_near (P := fun x => M.rep x j ≠ 0)
      ⟨j, hj, univ, univ_mem, fun _ ht _ => ht⟩
  obtain ⟨U, hU, ho, h₀⟩ := mem_nhds_iff.mp (ha.and (L.plot.eventually_plot.and hp))
  refine ⟨(L.g, U), ?_, ho, fun _ ht => (hU ht).1, fun _ ht => (hU ht).2⟩
  apply L.near_of_eventually
  filter_upwards [ho.mem_nhds h₀] with t ht
  exact ⟨t, ht, rfl⟩

theorem countable_source_charts (hs : N.SmoothOfDim d) (hf : N.PreservesPlots M f) (j : Fin n) :
    ∃ C : Set ((Vec d → Y) × Set (Vec d)), C.Countable ∧
      (∀ c ∈ C, IsOpen c.2 ∧ AnalyticOnNhd ℂ (M.chart j ∘ f ∘ c.1) c.2 ∧
        ∀ t ∈ c.2, N.Plot (fun s => c.1 (t + s)) ∧ M.rep (f (c.1 t)) j ≠ 0) ∧
      {y | M.rep (f y) j ≠ 0} ⊆ ⋃ c ∈ C, c.1 '' c.2 := by
  let S := {z : N.Points | M.rep (f (N.value z)) j ≠ 0}
  choose c hc hc' using fun z : S => exists_source_chart hs hf j (y := N.value z) z.property
  let W (z : S) := N.value ⁻¹' ((c z).1 '' (c z).2)
  have hW (z : S) : W z ∈ 𝓝 z.val :=
    (N.eventually_point_iff (N.value z) (· ∈ W z)).mpr (hc z)
  obtain ⟨T, hT, ht⟩ := (HereditarilyLindelofSpace.isLindelof S).elim_nhds_subcover'
    (fun z hz => W ⟨z, hz⟩) (fun z hz => hW ⟨z, hz⟩)
  refine ⟨c '' T, hT.image c, ?_, ?_⟩
  · rintro _ ⟨z, _, rfl⟩
    exact hc' z
  · intro y hy
    obtain ⟨z, hz, hzy⟩ := mem_iUnion₂.mp (ht (show N.point y ∈ S from hy))
    exact mem_iUnion₂.mpr ⟨c z, ⟨z, hz, rfl⟩, hzy⟩

end ZilberPink.Coordinates.ProjectiveModel
