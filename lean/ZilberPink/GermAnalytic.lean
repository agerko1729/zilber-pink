import ZilberPink.ComplexTopology
import ZilberPink.CompactCurve
import ZilberPink.PrimeChartPlot

/-!
# Analytic functions in affine coordinates

We use germs at complex points of the model. The formula
extends holomorphically to an ambient affine chart.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n}
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {x : X} {f : X → E} {g : X → F}

/-- Holomorphic in affine coordinates near a point. -/
def GermAnalytic (M : ProjectiveModel X n) (f : X → E) (x : X) : Prop :=
  ∃ j, M.rep x j ≠ 0 ∧ ∃ h : Vec n → E, AnalyticAt ℂ h (M.chart j x) ∧
    M.Near x (fun y => f y = h (M.chart j y))

theorem germAnalytic_chart {j : Fin n} (hj : M.rep x j ≠ 0) : M.GermAnalytic (M.chart j) x :=
  ⟨j, hj, id, analyticAt_id, M.near_of_forall x fun _ => rfl⟩

theorem GermAnalytic.plot {p : Vec d → X} (hf : M.GermAnalytic f (p 0)) (hp : M.Plot p) :
    AnalyticAt ℂ (f ∘ p) 0 := by
  obtain ⟨j, hj, h, ha, he⟩ := hf
  apply (ha.comp_of_eq (hp.analytic_chart hj) rfl).congr
  exact (hp.eventually_of_near he).mono fun _ h => h.symm

theorem GermAnalytic.continuousAt (hf : M.GermAnalytic f x) : ContinuousAt (f ∘ M.value) (M.point x) := by
  obtain ⟨j, hj, h, ha, he⟩ := hf
  have h' := ha.continuousAt.comp_of_eq (M.continuousAt_chart hj) rfl
  apply h'.congr_of_eventuallyEq
  exact (M.eventually_point_iff _ _).mpr he

theorem GermAnalytic.near [CompleteSpace E] (hf : M.GermAnalytic f x) : M.Near x (M.GermAnalytic f) := by
  obtain ⟨j, hj, h, ha, he⟩ := hf
  have hv : M.Near x (fun y => M.rep y j ≠ 0 ∧ AnalyticAt ℂ h (M.chart j y)) :=
    ⟨j, hj, _, ha.eventually_analyticAt, fun _ hi hb => ⟨hi, hb⟩⟩
  exact (hv.and he.near).mono fun y hy => ⟨j, hy.1.1, h, hy.1.2, hy.2⟩

theorem GermAnalytic.comp (hf : M.GermAnalytic f x) {a : E → F} (ha : AnalyticAt ℂ a (f x)) :
    M.GermAnalytic (a ∘ f) x := by
  obtain ⟨j, hj, h, hh, he⟩ := hf
  exact ⟨j, hj, a ∘ h, ha.comp_of_eq hh he.self.symm, he.mono fun _ ht => congrArg a ht⟩

theorem GermAnalytic.of_plot (P : M.LocalPlot univ x d) (hf : AnalyticAt ℂ (f ∘ P.g) 0) :
    M.GermAnalytic f x := by
  refine ⟨P.j, (P.recovers.self (mem_univ x)).1, (f ∘ P.g) ∘ P.q,
    hf.comp_of_eq P.analytic P.origin, ?_⟩
  exact P.recovers.mono fun y hy => (congrArg f (hy (mem_univ y)).2).symm

theorem GermAnalytic.prod (P : M.LocalPlot univ x d) (hf : M.GermAnalytic f x)
    (hg : M.GermAnalytic g x) : M.GermAnalytic (fun y => (f y, g y)) x :=
  of_plot P (((P.center.symm ▸ hf).plot P.plot).prod ((P.center.symm ▸ hg).plot P.plot))

theorem LocalPlot.germAnalytic_parameters {S : Set X} (A : M.LocalPlot S x d) :
    M.GermAnalytic (A.q ∘ M.chart A.j) x :=
  (germAnalytic_chart (A.recovers.self (A.center ▸ A.lands.self_of_nhds)).1).comp A.analytic

/-- A smooth parametrization gives compact neighborhoods arbitrarily
close to its center in the classical topology. -/
theorem LocalPlot.compact_nhds (A : M.LocalPlot univ x d) {U : Set M.Points} (hu : U ∈ 𝓝 (M.point x)) :
    ∃ K ∈ 𝓝 (M.point x), IsCompact K ∧ K ⊆ U := by
  have he := A.plot.continuousAt_point.tendsto
  rw [Function.comp_apply, A.center] at he
  obtain ⟨ε, hp, hh⟩ := Metric.mem_nhds_iff.mp (A.plot.eventually_plot.and (he.eventually hu))
  let W := Metric.closedBall (0 : Vec d) (ε / 2)
  have hw : W ⊆ Metric.ball 0 ε := Metric.closedBall_subset_ball (half_lt_self hp)
  let K := (M.point ∘ A.g) '' W
  have hc := continuousOn_point_of_plots (M := M) (f := A.g) (U := W) (fun _ ht => (hh (hw ht)).1)
  refine ⟨K, (M.eventually_point_iff x _).mpr (A.near_of_eventually ?_),
    (isCompact_closedBall _ _).image_of_continuousOn hc, ?_⟩
  · filter_upwards [Metric.closedBall_mem_nhds _ (half_pos hp)] with t ht
    exact ⟨t, ht, rfl⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact (hh (hw ht)).2

end ZilberPink.Coordinates.ProjectiveModel
