import ZilberPink.GermAnalytic

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n}
    {Y : Subvariety X} {y : X}

/-- Immersivity holds in any affine chart containing the center. -/
theorem ImmersedPlot.injective_chart (P : M.ImmersedPlot Y y d) {j : Fin n} (hj : M.rep y j ≠ 0) :
    Function.Injective (fderiv ℂ (M.chart j ∘ P.g) 0) := by
  let f := M.chart j ∘ P.g
  let R := fun (x : Vec n) (i : Fin n) => x i / x P.j
  have hj₀ : M.rep (P.g 0) j ≠ 0 := by rwa [P.center]
  have hf : AnalyticAt ℂ f 0 := P.plot.analytic_chart hj₀
  have hp : f 0 P.j ≠ 0 := div_ne_zero P.chart.self_of_nhds hj₀
  have hR : AnalyticAt ℂ R (f 0) := analyticAt_pi_iff.mpr fun i =>
    (analyticAt_pi_iff.mp analyticAt_id i).div (analyticAt_pi_iff.mp analyticAt_id P.j) hp
  have hj' : ∀ᶠ t in 𝓝 (0 : Vec d), M.rep (P.g t) j ≠ 0 :=
    P.plot.eventually_of_near (P := fun x => M.rep x j ≠ 0)
      ⟨j, hj₀, Set.univ, univ_mem, fun _ h _ => h⟩
  have he : R ∘ f =ᶠ[𝓝 0] M.chart P.j ∘ P.g :=
    hj'.mono fun t ht => funext fun i => div_div_div_cancel_right₀ ht _ _
  intro u v huv
  apply P.immersed
  rw [← he.fderiv_eq, fderiv_comp 0 hR.differentiableAt hf.differentiableAt]
  exact congrArg (fderiv ℂ R (f 0)) huv

end ZilberPink.Coordinates.ProjectiveModel
