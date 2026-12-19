import ZilberPink.SPProductPlot
import ZilberPink.SmoothImmersion
import ZilberPink.ComplexTopology
import ZilberPink.YPCovering

/-!
# Local parameters in the classical topology

The smooth projective coordinate charts admit inverses on
neighborhoods. Both maps can be defined arbitrarily outside
those neighborhoods.
-/

namespace ZilberPink.Coordinates.TraceBound

open Set Filter Metric
open scoped Topology

structure Parameter {Y : Type*} [TopologicalSpace Y] (x : Y) (d : ℕ) where
  g : Vec d → Y
  q : Y → Vec d
  start : g 0 = x
  gc : ∀ᶠ t in 𝓝 0, ContinuousAt g t ∧ q (g t) = t
  qc : ∀ᶠ y in 𝓝 x, ContinuousAt q y ∧ g (q y) = y

variable {Y : Type*} [TopologicalSpace Y] {d : ℕ} {x : Y} (A : Parameter x d)

theorem Parameter.origin : A.q x = 0 := by simpa only [A.start] using A.gc.self_of_nhds.2

theorem Parameter.to_center : Tendsto A.g (𝓝 0) (𝓝 x) := by
  simpa only [A.start] using A.gc.self_of_nhds.1.tendsto

theorem Parameter.to_origin : Tendsto A.q (𝓝 x) (𝓝 0) := by
  simpa only [A.origin] using A.qc.self_of_nhds.1.tendsto

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}

theorem base_parameter (hs : M.SmoothOfDim d) (y : M.Points) :
    ∃ A : Parameter y d, M.Plot (M.value ∘ A.g) := by
  let x := M.value y
  obtain ⟨B⟩ := hs.immersedPlot x
  let g := M.point ∘ B.g
  let q := B.q ∘ M.chart B.j ∘ M.value
  have hj : M.rep x B.j ≠ 0 := by simpa only [B.center] using B.chart.self_of_nhds
  have hg : ∀ᶠ t in 𝓝 0, ContinuousAt g t ∧ q (g t) = t := by
    filter_upwards [B.plot.eventually_plot, B.eventually_parameters] with t ht he
    refine ⟨?_, he⟩
    have hl : ContinuousAt (fun z : Vec d => z - t) t := continuousAt_id.sub continuousAt_const
    simpa only [g, Function.comp_def, add_sub_cancel] using ht.continuousAt_point.comp_of_eq hl (sub_self t)
  have hrec := (M.eventually_point_iff x (fun z => M.rep (M.value z) B.j ≠ 0 ∧ g (q z) = z)).mpr
    (B.recovers.mono fun u hu => ⟨(hu (mem_univ u)).1, congrArg M.point (hu (mem_univ u)).2⟩)
  have ha := (M.continuousAt_chart hj).eventually B.analytic.eventually_analyticAt
  have hq : ∀ᶠ z in 𝓝 y, ContinuousAt q z ∧ g (q z) = z := by
    filter_upwards [hrec, ha] with z hz h
    exact ⟨h.continuousAt.comp (M.continuousAt_chart hz.1), hz.2⟩
  exact ⟨⟨g, q, congrArg M.point B.center, hg, hq⟩, B.plot⟩

end ZilberPink.Coordinates.TraceBound
