import ZilberPink.ImmersedDerivative
import ZilberPink.InjectiveSection
import ZilberPink.RegularGerm

/-!
# Smooth analytic germs and projective charts

In a normalized affine chart, immersive parameters with an
analytic recovery map give a holomorphic parametrization with
both inverse identities. The argument works in every chart
containing the point.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open ComplexGerms Filter Set
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n d : ℕ} (M : ProjectiveModel X n)
  {Z : Subvariety X} {j : Fin n} {x : X}

theorem immersedPlot_of_regularAt (hx : M.rep x j ≠ 0)
    (h : RegularAt (M.affinePiece j Z) (M.chart j x) d) :
    Nonempty (M.ImmersedPlot Z x d) := by
  classical
  obtain ⟨g, q, hg, hq, hg₀, hz, hr⟩ := h
  have hq₀ : q (M.chart j x) = 0 := by rw [← hg₀, hz.self_of_nhds.2]
  let P := fun (t : Vec d) y => y ∈ (Z : Set X) ∧ M.rep y j ≠ 0 ∧ M.chart j y = g t
  let f := fun t => if ht : ∃ y, P t y then ht.choose else x
  have hf (t) (ht : ∃ y, P t y) : P t (f t) := by
    simpa only [f, dif_pos ht] using ht.choose_spec
  have hf' : ∀ᶠ t in 𝓝 0, P t (f t) := hz.mono fun t ht => hf t ht.1
  have hl := hf'.mono fun _ h => h.2.1
  have heq : M.chart j ∘ f =ᶠ[𝓝 0] g := hf'.mono fun _ h => h.2.2
  have h₀ : f 0 = x := eq_of_chart_eq hl.self_of_nhds hx (heq.eq_of_nhds.trans hg₀)
  have hrec : M.Near x (fun y => y ∈ (Z : Set X) → M.rep y j ≠ 0 ∧ f (q (M.chart j y)) = y) := by
    refine ⟨j, hx, _, hr, fun y hy he hyZ => ?_⟩
    have heq := he ⟨y, hyZ, hy, rfl⟩
    have hfy := hf (q (M.chart j y)) ⟨y, hyZ, hy, heq.symm⟩
    exact ⟨hy, eq_of_chart_eq hfy.2.1 hy (hfy.2.2.trans heq)⟩
  refine ⟨⟨⟨j, f, q, ⟨j, hl, hg.congr heq.symm⟩, h₀, hf'.mono (fun _ h => h.1),
    hq, hq₀, hrec⟩, hl, ?_⟩⟩
  change Function.Injective (fderiv ℂ (M.chart j ∘ f) 0)
  rw [heq.fderiv_eq]
  have he' : q ∘ g =ᶠ[𝓝 0] id := hz.mono fun _ h => h.2
  have hh : Function.Injective (fderiv ℂ (q ∘ g) 0) := by
    rw [he'.fderiv_eq, fderiv_id]
    exact Function.injective_id
  rw [← hg₀] at hq
  rw [fderiv_comp _ hq.differentiableAt hg.differentiableAt] at hh
  exact fun _ _ h => hh (congrArg (fderiv ℂ q (g 0)) h)

theorem regularAt_of_immersedPlot (P : M.ImmersedPlot Z x d) (hx : M.rep x j ≠ 0) :
    RegularAt (M.affinePiece j Z) (M.chart j x) d := by
  let g := M.chart j ∘ P.g
  have hx' : M.rep (P.g 0) j ≠ 0 := by rwa [P.center]
  have hg : AnalyticAt ℂ g 0 := P.plot.analytic_chart hx'
  have hg₀ : g 0 = M.chart j x := congrArg (M.chart j) P.center
  let R := fun (v : Vec n) (i : Fin n) => v i / v P.j
  have hp : M.rep x P.j ≠ 0 := by simpa only [P.center] using P.chart.self_of_nhds
  have ha : AnalyticAt ℂ R (M.chart j x) := analyticAt_pi_iff.mpr fun i =>
    (analyticAt_pi_iff.mp analyticAt_id i).div (analyticAt_pi_iff.mp analyticAt_id P.j) (div_ne_zero hp hx)
  have hR (y : X) (hy : M.rep y j ≠ 0) : R (M.chart j y) = M.chart P.j y :=
    funext fun _ => div_div_div_cancel_right₀ hy _ _
  let q := P.q ∘ R
  have hq : AnalyticAt ℂ q (M.chart j x) := P.analytic.comp_of_eq ha (hR x hx)
  have hq₀ : q (M.chart j x) = 0 := by simp only [q, Function.comp_apply, hR x hx, P.origin]
  obtain ⟨W, hW, hw⟩ := P.recovers.in_chart hx
  have hr : ∀ᶠ y in 𝓝 (M.chart j x), y ∈ M.affinePiece j Z → g (q y) = y := by
    filter_upwards [hW] with v hv h
    obtain ⟨y, hy, hyj, rfl⟩ := h
    simp only [g, q, Function.comp_apply, hR y hyj, (hw y hyj hv hy).2]
  have hl : ∀ᶠ t in 𝓝 0, g t ∈ M.affinePiece j Z := by
    have hn : M.Near (P.g 0) (fun y => M.rep y j ≠ 0) := ⟨j, hx', univ, univ_mem, fun _ h _ => h⟩
    filter_upwards [P.lands, P.plot.eventually_of_near hn] with t ht hj
    exact ⟨P.g t, ht, hj, rfl⟩
  obtain ⟨L, U, hU, hi⟩ := exists_injective_projection hg (P.injective_chart hx)
  have ht : Tendsto g (𝓝 0) (𝓝 (M.chart j x)) := by
    simpa only [hg₀] using hg.continuousAt.tendsto
  have hqt : Tendsto q (𝓝 (M.chart j x)) (𝓝 0) := by
    simpa only [hq₀] using hq.continuousAt.tendsto
  refine ⟨g, q, hg, hq, hg₀, ?_, hr⟩
  filter_upwards [hl, ht.eventually hr, (hqt.comp ht).eventually hU, hU] with t hl hr hq ht
  exact ⟨hl, hi hq ht (congrArg L (hr hl))⟩

end ZilberPink.Coordinates.ProjectiveModel
