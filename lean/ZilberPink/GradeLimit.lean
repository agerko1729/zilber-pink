import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix
import ZilberPink.LieInclusion
import ZilberPink.SheetDescent

/-!
# Limits of Hodge gradings in a fixed marking

The grading is the velocity of the Hodge circle divided by the
imaginary unit. Its dependence on the point along a holomorphic
plot is real analytic. A local parametrization therefore gives
continuity for convergence in projective coordinates. In particular,
if the Lie algebras along the filter lie in a fixed linear space,
the limiting grading belongs to that same space.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
  (V : Variation M r) {i x : X} {S : Set X} {j : Fin n}
  {I : Type*} {l : Filter I} {t : I → X}

/-- Velocity of the circle in the marked point group, after division
by the imaginary unit. -/
theorem grade_mem_markedLie (hi : x ∈ V.patch i) :
    grade V.weight V.label (V.H i x) ∈ lie (V.markedGroup i x) :=
  grade_mem_lie _ _ _ (V.polarized i x hi).basis

/-- A local parametrization at the limit suffices. Continuity of
the chosen splitting columns themselves is unnecessary. -/
theorem tendsto_grade_of_localPlot (P : M.LocalPlot S x d) (hx : x ∈ S) (hi : x ∈ V.patch i)
    (hxj : M.rep x j ≠ 0) (hj : ∀ᶠ s in l, M.rep (t s) j ≠ 0)
    (ht : Tendsto (M.chart j ∘ t) l (𝓝 (M.chart j x))) (hS : ∀ᶠ s in l, t s ∈ S) :
    Tendsto (fun s => grade V.weight V.label (V.H i (t s))) l (𝓝 (grade V.weight V.label (V.H i x))) := by
  let G := fun y => grade V.weight V.label (V.H i y)
  have h₀ : P.g 0 ∈ V.patch i := P.center.symm ▸ hi
  have hc : ContinuousAt (G ∘ P.g) 0 :=
    continuousAt_pi.mpr fun a => continuousAt_pi.mpr fun b => (V.grade_analyticAt P.plot h₀ a b).continuousAt
  have hg : Tendsto (G ∘ P.g) (𝓝 0) (𝓝 (G x)) := by
    simpa only [Function.comp_apply, P.center] using hc.tendsto
  intro U hU
  have hnear : M.Near x (fun y => y ∈ S → G y ∈ U) :=
    P.near_on_of_eventually hx (hg.eventually hU)
  exact ((hnear.eventually_of_chart_tendsto hxj hj ht).and hS).mono (fun _ h => h.1 h.2)

theorem tendsto_grade (hs : M.SmoothOfDim d) (hi : x ∈ V.patch i)
    (hxj : M.rep x j ≠ 0) (hj : ∀ᶠ s in l, M.rep (t s) j ≠ 0)
    (ht : Tendsto (M.chart j ∘ t) l (𝓝 (M.chart j x))) :
    Tendsto (fun s => grade V.weight V.label (V.H i (t s))) l (𝓝 (grade V.weight V.label (V.H i x))) := by
  obtain ⟨P⟩ := hs.exists_local_plot x
  exact V.tendsto_grade_of_localPlot P (mem_univ x) hi hxj hj ht (Eventually.of_forall (fun _ => mem_univ _))

/-- A fixed linear space containing the Lie algebras at the
approximating points contains the grading at the limit. -/
theorem grade_mem_of_lie_subset [l.NeBot] (hs : M.SmoothOfDim d) (hi : x ∈ V.patch i)
    (hxj : M.rep x j ≠ 0) (hj : ∀ᶠ s in l, M.rep (t s) j ≠ 0)
    (ht : Tendsto (M.chart j ∘ t) l (𝓝 (M.chart j x))) {R : Submodule ℂ (Mat r)}
    (hR : ∀ᶠ s in l, lie (V.markedGroup i (t s)) ⊆ (R : Set (Mat r))) :
    grade V.weight V.label (V.H i x) ∈ R := by
  apply R.closed_of_finiteDimensional.mem_of_tendsto (V.tendsto_grade hs hi hxj hj ht)
  filter_upwards [(V.openPatch i x hi).eventually_of_chart_tendsto hxj hj ht, hR] with s hsi hsub
  exact hsub (V.grade_mem_markedLie hsi)

end ZilberPink.Coordinates.Variation
