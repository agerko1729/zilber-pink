import ZilberPink.ABOCrossings
import ZilberPink.SPProductPlot

/-!
# Boundary charts on smooth curves

Every nonempty Zariski open in a smooth curve has
crossing charts. Combined with a projective curve
mapping onto the base this requires no further local
hypotheses at the omitted points.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set Filter
open scoped Topology
noncomputable section

variable {Y : Type} [TopologicalSpace Y] [IrreducibleSpace Y] {m : ℕ} {N : ProjectiveModel Y m}

theorem hasCrossingCharts_curve (hs : N.SmoothOfDim 1) {U : Set Y}
    (ho : IsOpen U) (hne : U.Nonempty) : N.HasCrossingCharts U := by
  intro y
  obtain ⟨L⟩ := hs.immersedPlot y
  by_cases hy : y ∈ U
  · let e := ContinuousLinearEquiv.prodUnique ℂ (Vec 1) (Vec 0)
    have ht : Tendsto e (𝓝 0) (𝓝 0) := by simpa using e.continuous.tendsto 0
    have h := L.plot.eventually_of_near (N.near_of_isOpen ho (L.center.symm ▸ hy))
    refine ⟨1,0,1,L.toLocalPlot,e,?_⟩
    filter_upwards [ht.eventually h] with t ht
    exact ⟨fun _ i => Fin.elim0 i,fun _ => ht⟩
  have ha : N.PlotAnalyticSet Uᶜ := (N.chartAnalyticSet_of_isClosed ho.isClosed_compl).plot_analytic
  have hn : N.Near y (fun z => z ∈ Uᶜ → z = y) := by
    apply (ha.near_or_isolated hs y).resolve_left
    intro h
    obtain ⟨z,hz⟩ := hne
    exact (N.subset_closed_of_near (Y := whole Y) ho.isClosed_compl (mem_univ y)
      (h.mono fun _ ht _ => ht) (mem_univ z)) hz
  have hv : ∀ᶠ t in 𝓝 0, L.g t ∈ U ↔ t ≠ 0 := by
    have hs : N.Near (L.g 0) (fun z => z ∈ Uᶜ → z = y) := by rwa [L.center]
    filter_upwards [L.plot.eventually_of_near hs,L.eventually_parameters] with t ht hp
    constructor
    · intro h h₀
      exact hy (L.center ▸ h₀ ▸ h)
    intro h₀
    by_contra h
    rw [ht h,L.origin] at hp
    exact h₀ hp.symm
  let e := ContinuousLinearEquiv.uniqueProd ℂ (Vec 1) (Vec 0)
  have ht : Tendsto e (𝓝 0) (𝓝 0) := by simpa using e.continuous.tendsto 0
  refine ⟨0,1,1,L.toLocalPlot,e,?_⟩
  filter_upwards [ht.eventually hv] with t ht
  refine ht.trans ⟨fun h i hi => h ?_,fun h h₀ => h 0 (congrFun h₀ 0)⟩
  funext j
  change t.2 j = 0
  rwa [Subsingleton.elim j i]

end
end ZilberPink.Coordinates.ProjectiveModel
