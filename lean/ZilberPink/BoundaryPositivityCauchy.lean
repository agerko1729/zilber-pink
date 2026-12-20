import ZilberPink.AnalyticBoundary
import ZilberPink.AnalyticTranslation

/-! A holomorphic family of individually removable singularities extends
jointly by integration over a single circle. -/

namespace ZilberPink.Coordinates.BoundaryPositivity

open Filter Set Metric Weierstrass
open scoped Topology
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {s : E} {f : ℂ × E → ℂ}

theorem removable_family (ha : ∀ᶠ t in 𝓝 (0,s), t.1 ≠ 0 → AnalyticAt ℂ f t)
    (hr : ∀ᶠ y in 𝓝 s, ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ u =ᶠ[𝓝[≠] 0] fun z => f (z,y)) :
    ∃ g : ℂ × E → ℂ, AnalyticAt ℂ g (0,s) ∧ ∀ᶠ t in 𝓝 (0,s), t.1 ≠ 0 → g t = f t := by
  obtain ⟨A,hA,B,hB,h⟩ := mem_nhds_prod_iff.mp ha
  obtain ⟨r,hr',hK⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hA
  have hn (v : Boundary r) : v.val ≠ 0 := by
    have hu : ‖v.val‖ = r := by simp
    exact norm_ne_zero_iff.mp (hu.symm ▸ hr'.ne')
  let p : C(Boundary r, ℂ × E) := ⟨fun z => (z.val,s),by fun_prop⟩
  have hp (z : Boundary r) : AnalyticAt ℂ f (p z) :=
    h (show p z ∈ A ×ˢ B from ⟨hK (sphere_subset_closedBall z.property),mem_of_mem_nhds hB⟩) (hn z)
  obtain ⟨H,hH,he⟩ := ComplexGerms.analytic_translation p hp
  let v := fun t : ℂ × E => ((0:ℂ),t.2-s)
  let D := fun t : ℂ × E => coordinate r - t.1 • 1
  have hv : AnalyticAt ℂ v (0,s) := analyticAt_const.prod (analyticAt_snd.sub analyticAt_const)
  have hv₀ : v (0,s) = 0 := by simp [v]
  have hd : AnalyticAt ℂ D (0,s) := analyticAt_const.sub (analyticAt_fst.smul analyticAt_const)
  have hu : IsUnit (D (0,s)) := isUnit_coordinate_sub (by simpa using hr')
  let g := fun t => cauchyIntegral hr'.le (H (v t) * Ring.inverse (D t))
  have hg : AnalyticAt ℂ g (0,s) := ((cauchyIntegral hr'.le).analyticAt _).comp
    ((hH.comp_of_eq hv hv₀).mul ((analyticOnNhd_inverse _ hu).comp hd))
  refine ⟨g,hg,?_⟩
  have ht : Tendsto v (𝓝 (0,s)) (𝓝 0) := by simpa only [hv₀] using hv.continuousAt.tendsto
  filter_upwards [ht.eventually he,(continuous_fst.tendsto (0,s)).eventually (ball_mem_nhds 0 hr'),
    (continuous_snd.tendsto (0,s)).eventually hr,(continuous_snd.tendsto (0,s)).eventually hB]
    with t ht hz hu hb ht₀
  obtain ⟨u,hu,hu'⟩ := hu
  let U := fun z : ℂ => if z = 0 then u 0 else f (z,t.2)
  have he : U =ᶠ[𝓝 0] u := by
    filter_upwards [eventually_nhdsWithin_iff.mp hu'] with z hz
    by_cases h₀ : z = 0
    · simp [U,h₀]
    exact (if_neg h₀).trans (hz h₀).symm
  have hU : DifferentiableOn ℂ U (closedBall 0 r) := by
    intro z hz
    by_cases h₀ : z = 0
    · subst z
      exact (hu.congr he.symm).differentiableAt.differentiableWithinAt
    have hh : AnalyticAt ℂ (fun z => f (z,t.2)) z :=
      (h (show (z,t.2) ∈ A ×ˢ B from ⟨hK hz,hb⟩) h₀).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
    apply DifferentiableAt.differentiableWithinAt
    apply hh.differentiableAt.congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds h₀] with y hy
    exact if_neg hy
  have hc (z : Boundary r) : H (v t) z = U z.val := by
    rw [ht z]
    simp [U,hn z,v,p]
  have he' := boundary_formula hr'.le hU (mem_ball_zero_iff.mp hz) (H (v t)) hc
  change U t.1 = g t at he'
  simpa only [U,if_neg ht₀,Prod.mk.eta] using he'.symm

end
end ZilberPink.Coordinates.BoundaryPositivity
