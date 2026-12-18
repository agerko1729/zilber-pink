import ZilberPink.ArithmeticLocalPlot
import ZilberPink.PrimeChartPlot
import ZilberPink.ProjectiveDimension
import ZilberPink.SheetDescent

/-!
# Hodge sheets at the defining point of an arithmetic curve

The relation chart has a coordinate left inverse. Its differential is
injective, so the number of parameters is bounded by the dimension of
the arithmetic closure. Only the germ at its defining point is used.
-/

namespace ZilberPink.Coordinates

open Filter Set
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n d r : ℕ} {M : ProjectiveModel X n}
  {Y : Subvariety X} {i x : X} {j : Fin n}

namespace ProjectiveModel.StableOverAlgebraics

theorem immersedPlot_of_specializationChart (hM : M.StableOverAlgebraics)
    (he : M.arithmeticClosure {x} = (Y : Set X)) (hj : M.rep x j ≠ 0)
    (Q : Specialization.Chart (M.chart j x) d) : Nonempty (M.ImmersedPlot Y x d) := by
  have hx : x ∈ (Y : Set X) := he ▸ M.subset_arithmeticClosure {x} (mem_singleton x)
  have h : ∃ y ∈ (Y : Set X), M.rep y j ≠ 0 := ⟨x, hx, hj⟩
  apply M.immersedPlot_of_chart (h := h) hj
  refine ⟨Q.idx, Q.g, Q.analytic, Q.center, Q.coords, ?_, ?_⟩
  · have ht : Tendsto Q.g (𝓝 0) (𝓝 (M.chart j x)) := by
      simpa only [Q.center] using Q.analytic.continuousAt.tendsto
    have hv := hM.eventually_chart_of_specializes (he ▸ hM.arithmeticClosure_defined {x}) hx hj
    filter_upwards [Q.lands, ht.eventually hv] with t hl hp
    exact M.affinePiece_subset j Y h (hp hl)
  · filter_upwards [Q.recover, M.eventually_affinePiece j Y h hj] with w hr hw hl
    obtain ⟨y, hy, hyj, rfl⟩ := hw hl
    exact hr ((M.mem_arithmeticClosure_iff_chart hj hyj).mp (he.symm ▸ hy))

end ProjectiveModel.StableOverAlgebraics

namespace Variation

private theorem boundedSheetAlternative_of_local_point (V : Variation M r)
    (hx : x ∈ (Y : Set X)) (P : M.LocalPlot (Y : Set X) x 0) (K : ℕ) :
    V.BoundedSheetAlternative Y i x K := by
  have hn : M.Near x (fun y => y ∈ (Y : Set X) → y = x) := by
    apply P.near_on_of_eventually hx
    exact Eventually.of_forall fun t => (congrArg P.g (Subsingleton.elim t 0)).trans P.center
  intro v _ _
  by_cases h : v ∈ piece V.label (V.H i x) 0
  · left
    exact hn.mono fun y hy hY _ => (hy hY).symm ▸ h
  · right
    refine ⟨∅, isClosed_empty, fun hn' => hn' hx, hn.mono ?_⟩
    exact fun y hy hY _ hv => h (hy hY ▸ hv)

/-- A point or curve envelope suffices for all the tensor sheet
alternatives, even when the ambient base is singular. -/
theorem sheets_of_curve_envelope [IrreducibleSpace X] (V : Variation M r)
    (hM : M.StableOverAlgebraics) (he : M.arithmeticClosure {x} = (Y : Set X))
    (hi : x ∈ V.patch i) (hd : sdim Y ≤ 1) :
    ∀ m k K, (V.tensorVariation m k).BoundedSheetAlternative Y i x K := by
  have hx : x ∈ (Y : Set X) := he ▸ M.subset_arithmeticClosure {x} (mem_singleton x)
  obtain ⟨j, hj⟩ : ∃ j, M.rep x j ≠ 0 := by
    by_contra! h
    exact M.nonzero x (funext h)
  obtain ⟨d, ⟨Q⟩⟩ := Specialization.exists_chart (M.chart j x)
  obtain ⟨P⟩ := hM.immersedPlot_of_specializationChart he hj Q
  have hb := M.immersion_dim_le (M.height_lt_top (whole X)) P.lands P.chart
    (P.plot.analytic_chart P.chart.self_of_nhds) P.immersed
  have hle : (d : ℤ) ≤ 1 := hb.trans hd
  intro m k K
  rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
  · exact (V.tensorVariation m k).boundedSheetAlternative_of_local_point hx P.toLocalPlot K
  · exact (V.tensorVariation m k).boundedSheetAlternative_of_local_curve rfl hx hi Subset.rfl
      P.toLocalPlot K

end Variation
end ZilberPink.Coordinates
