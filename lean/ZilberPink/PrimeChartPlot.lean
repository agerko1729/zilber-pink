import ZilberPink.AffinePiece
import ZilberPink.LocalChart
import ZilberPink.PeriodSource

/-!
# From affine prime coordinates to a plot with an injective derivative

The local inverse is a coordinate projection followed by a translation.
This identifies the entire nearby subvariety, in both directions.
-/

namespace ZilberPink.Coordinates

open Filter
open scoped Topology

variable {n d : ℕ}

theorem LocalChart.injective_fderiv {A : Set (Vec n)} {v : Vec n}
    (c : LocalChart A v d) : Function.Injective (fderiv ℂ c.g 0) := by
  let p := fun w : Vec n => w ∘ c.idx
  have hp : AnalyticAt ℂ p (c.g 0) :=
    analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mp analyticAt_id (c.idx i)
  have he : p ∘ c.g =ᶠ[𝓝 0] fun t => p v + t := c.coords
  have hi : Function.Injective (fderiv ℂ (p ∘ c.g) 0) := by
    rw [he.fderiv_eq, fderiv_const_add, fderiv_fun_id]
    exact Function.injective_id
  rw [fderiv_comp _ hp.differentiableAt c.analytic.differentiableAt] at hi
  exact fun _ _ h => hi (congrArg (fderiv ℂ p (c.g 0)) h)

namespace ProjectiveModel

variable {X : Type} [TopologicalSpace X] (M : ProjectiveModel X n)
    {j : Fin n} {Z : Subvariety X} {x : X}

/-- A two-sided local parametrization with immersive differential. -/
structure ImmersedPlot (Z : Subvariety X) (x : X) (d : ℕ) extends M.LocalPlot (Z : Set X) x d where
  chart : ∀ᶠ t in 𝓝 (0 : Vec d), M.rep (g t) j ≠ 0
  immersed : Function.Injective (fderiv ℂ (M.chart j ∘ g) 0)

/-- Restrict to the classical neighborhood missing the excluded cone. -/
theorem immersedPlot_of_chart {h : ∃ x ∈ (Z : Set X), M.rep x j ≠ 0}
    (hj : M.rep x j ≠ 0)
    (c : LocalChart (PrimeChart.locus (M.chartPrime j Z h)) (M.chart j x) d) :
    Nonempty (M.ImmersedPlot Z x d) := by
  classical
  let P := fun (t : Vec d) y => y ∈ (Z : Set X) ∧ M.rep y j ≠ 0 ∧ M.chart j y = c.g t
  let f := fun t => if ht : ∃ y, P t y then ht.choose else x
  have hf (t) (ht : ∃ y, P t y) : P t (f t) := by
    simpa only [f, dif_pos ht] using ht.choose_spec
  have ht : Tendsto c.g (𝓝 0) (𝓝 (M.chart j x)) := by
    simpa only [c.center] using c.analytic.continuousAt.tendsto
  have hm : ∀ᶠ t in 𝓝 0, P t (f t) := by
    filter_upwards [c.lands, ht.eventually (M.eventually_affinePiece j Z h hj)] with t hl he
    exact hf t (he hl)
  have hl := hm.mono fun _ h => h.2.1
  have he : M.chart j ∘ f =ᶠ[𝓝 0] c.g := hm.mono fun _ h => h.2.2
  let q := fun w : Vec n => w ∘ c.idx - M.chart j x ∘ c.idx
  have hq : AnalyticAt ℂ q (M.chart j x) :=
    (analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mp analyticAt_id (c.idx i)).sub analyticAt_const
  have h₀ : f 0 = x := eq_of_chart_eq hl.self_of_nhds hj (he.eq_of_nhds.trans c.center)
  have hr : M.Near x (fun y => y ∈ (Z : Set X) → M.rep y j ≠ 0 ∧ f (q (M.chart j y)) = y) := by
    refine ⟨j, hj, _, c.recover, fun y hy hw hyZ => ?_⟩
    have hey := hw (M.affinePiece_subset j Z h ⟨y, hyZ, hy, rfl⟩)
    have hg := hf (q (M.chart j y)) ⟨y, hyZ, hy, hey.symm⟩
    exact ⟨hy, eq_of_chart_eq hg.2.1 hy (hg.2.2.trans hey)⟩
  refine ⟨⟨⟨j, f, q, ⟨j, hl, c.analytic.congr he.symm⟩, h₀, hm.mono (fun _ h => h.1),
    hq, sub_self _, hr⟩, hl, ?_⟩⟩
  change Function.Injective (fderiv ℂ (M.chart j ∘ f) 0)
  rw [he.fderiv_eq]
  exact c.injective_fderiv

end ProjectiveModel
end ZilberPink.Coordinates
