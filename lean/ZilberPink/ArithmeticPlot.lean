import ZilberPink.ChartSpecialization
import ZilberPink.DominatingSheet
import ZilberPink.OrdinaryLimit
import ZilberPink.TupleChart

/-!
# A local parametrization of the arithmetic locus at its defining point

The arithmetic closure is taken in the fixed projective model.
The point itself is generic for equations over the algebraic
numbers on this closure. No smoothness assertion about its
other points is required.
-/

namespace ZilberPink.Coordinates

open Filter
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}

namespace ProjectiveModel.StableOverAlgebraics

variable (h : M.StableOverAlgebraics) {x : X} {j : Fin n}

include h in
theorem localPlot_of_specializationChart {d : ℕ} (hj : M.rep x j ≠ 0)
    (Q : Specialization.Chart (M.chart j x) d) :
    Nonempty (M.LocalPlot (M.arithmeticClosure {x}) x d) := by
  have hx := M.subset_arithmeticClosure {x} (Set.mem_singleton x)
  let u := M.chart j x ∘ Q.idx
  let g := fun t : Vec d => Q.g (t - u)
  have ha : AnalyticAt ℂ (fun t : Vec d => t - u) u := analyticAt_id.sub analyticAt_const
  have ht : Tendsto (fun t : Vec d => t - u) (𝓝 u) (𝓝 0) := by
    simpa only [sub_self] using ha.continuousAt.tendsto
  have hg : Tendsto Q.g (𝓝 0) (𝓝 (M.chart j x)) := by
    simpa only [Q.center] using Q.analytic.continuousAt.tendsto
  refine localPlot_of_section (j := j) hx Q.idx g (Q.analytic.comp_of_eq ha (sub_self u)) ?_ ?_
  · have hv := h.eventually_chart_of_specializes (h.arithmeticClosure_defined {x}) hx hj
    filter_upwards [ht.eventually Q.lands, ht.eventually (hg.eventually hv)] with t hl hp
    exact hp hl
  · refine ⟨j, hj, _, Q.recover, fun y hy hrec hY => ?_⟩
    exact ⟨hy, hrec ((M.mem_arithmeticClosure_iff_chart hj hy).mp hY)⟩

include h in
/-- Every point has an analytic parametrization of its own
arithmetic locus, including points singular in the ambient base. -/
theorem localPlot_arithmeticClosure (x : X) :
    ∃ d, Nonempty (M.LocalPlot (M.arithmeticClosure {x}) x d) := by
  obtain ⟨j, hj⟩ : ∃ j, M.rep x j ≠ 0 := by
    by_contra! hz
    exact M.nonzero x (funext hz)
  obtain ⟨d, ⟨Q⟩⟩ := Specialization.exists_chart (M.chart j x)
  exact ⟨d, h.localPlot_of_specializationChart hj Q⟩

end ProjectiveModel.StableOverAlgebraics

namespace Variation

variable {r : ℕ} (V : Variation M r) {Y : Subvariety X} {x i : X}

/-- At the defining point of the arithmetic locus, the
bounded-sheet alternative requires no separate chart hypothesis. -/
theorem sheet_of_arithmeticClosure (hM : M.StableOverAlgebraics)
    (he : M.arithmeticClosure {x} = (Y : Set X)) (hi : x ∈ V.patch i)
    (hs : ∀ m k K, ∃ B : (V.tensorVariation m k).BoundedPresentation K, B.GenericallyOpenOver Y) :
    ∀ m k K, (V.tensorVariation m k).BoundedSheetAlternative Y i x K := by
  have hx : x ∈ (Y : Set X) := he ▸ M.subset_arithmeticClosure {x} (Set.mem_singleton x)
  obtain ⟨d, hp⟩ := hM.localPlot_arithmeticClosure x
  rw [he] at hp
  obtain ⟨P⟩ := hp
  intro m k K
  obtain ⟨B, ho⟩ := hs m k K
  exact B.boundedSheetAlternative ho rfl hx hi P

end Variation
end ZilberPink.Coordinates
