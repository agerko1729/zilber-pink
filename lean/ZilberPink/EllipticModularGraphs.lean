import ZilberPink.ADCGraph
import ZilberPink.ACHOmission

/-!
# Closed fibers and algebraic scalar graphs

The meromorphic disk test for closed sets gives a dichotomy for
each scalar value separately. Omission then excludes essential singularities.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n} {f : X → ℂ}

theorem meromorphicEnds_of_closed_fibers (ha : ∀ x, M.GermAnalytic f x)
    (hc : ∀ c, IsClosed (f ⁻¹' {c})) : M.MeromorphicEnds f := by
  intro g hg hm
  apply WeightedDisk.meromorphic_of_dichotomy
  · filter_upwards [eventually_mem_unitDisk] with t ht
    obtain ⟨j,hj,k,hk,he⟩ := ha (g t)
    apply (hk.comp_of_eq ((hg t ht).analytic_chart hj) rfl).congr
    have h := (M.eventually_point_iff (g t) (fun x => f (M.value x) = k (M.chart j (M.value x)))).mpr he
    exact ((hg t ht).continuousAt.eventually h).mono fun _ h' => h'.symm
  intro c
  by_cases hh : ∃ᶠ t in 𝓝[≠] (0 : ℂ), g t ∈ f ⁻¹' {c}
  · exact Or.inl (hm.eventually_mem (hc c) hh)
  exact Or.inr (not_frequently.mp hh)

theorem isClosed_graph_of_closed_fibers (ha : ∀ x, M.GermAnalytic f x)
    (hc : ∀ c, IsClosed (f ⁻¹' {c})) : IsClosed (M.scalarGraph f) :=
  isClosed_scalarGraph ha (meromorphicEnds_of_closed_fibers ha hc)

end ZilberPink.Coordinates.ProjectiveModel
