import ZilberPink.LocalBranchMinor

/-! # Holomorphic precomposition and postcomposition preserve minor vanishing -/

namespace ZilberPink.ComplexGerms.LocalBranch

open Coordinates Function Filter
open scoped Topology
variable {d k n l m : ℕ} {f : Vec d → Vec n} {g : Vec n → Vec l} {x : Vec d}

private theorem near_test (x : Vec d) :
    Tendsto (fun t : Directions d n k => x+t.2) (𝓝 0) (𝓝 x) := by
  have h : Continuous (fun t : Directions d n k => x+t.2) := continuous_const.add continuous_snd
  simpa using h.tendsto 0

theorem Thick.congr {f' : Vec d → Vec n} (h : Thick k m f x) (he : f =ᶠ[𝓝 x] f') : Thick k m f' x := by
  apply Deep.congr h
  filter_upwards [(near_test x).eventually he.eventually_nhds] with t ht
  unfold minor
  rw [Filter.EventuallyEq.fderiv_eq ht]

theorem Thick.pre (h : Thick k m g (f x)) (hg : AnalyticAt ℂ g (f x)) (hf : AnalyticAt ℂ f x) :
    Thick k m (g ∘ f) x := by
  let p := fun t : Directions d l k => x+t.2
  have hp : AnalyticAt ℂ p 0 := analyticAt_const.add analyticAt_snd
  have hp₀ : p 0 = x := by simp [p]
  let T := fun t : Directions d l k => ((t.1.1,(fderiv ℂ f (p t)).comp t.1.2), f (p t)-f x)
  have hT : AnalyticAt ℂ T 0 :=
    ((analyticAt_fst.comp analyticAt_fst).prod (analytic_comp (hf.fderiv.comp_of_eq hp hp₀)
      (analyticAt_snd.comp analyticAt_fst))).prod ((hf.comp_of_eq hp hp₀).sub analyticAt_const)
  have h₀ : T 0 = 0 := by simp [T,hp₀]
  refine (Deep.comp h hT h₀).congr ?_
  filter_upwards [(near_test x).eventually hf.eventually_analyticAt,
    (near_test x).eventually (hf.continuousAt.eventually hg.eventually_analyticAt)] with t h₁ h₂
  simp only [minor,comp_apply,T,p,add_sub_cancel,fderiv_comp _ h₂.differentiableAt h₁.differentiableAt,
    ContinuousLinearMap.comp_assoc]

theorem Thick.post (h : Thick k m f x) (hg : AnalyticAt ℂ g (f x)) (hf : AnalyticAt ℂ f x) :
    Thick k m (g ∘ f) x := by
  let p := fun t : Directions d l k => x+t.2
  have hp : AnalyticAt ℂ p 0 := analyticAt_const.add analyticAt_snd
  have hp₀ : p 0 = x := by simp [p]
  let T := fun t : Directions d l k => ((t.1.1.comp (fderiv ℂ g (f (p t))),t.1.2), t.2)
  have hT : AnalyticAt ℂ T 0 :=
    ((analytic_comp (analyticAt_fst.comp analyticAt_fst) ((hg.fderiv.comp hf).comp_of_eq hp hp₀)).prod
      (analyticAt_snd.comp analyticAt_fst)).prod analyticAt_snd
  have h₀ : T 0 = 0 := by simp [T]
  refine (Deep.comp h hT h₀).congr ?_
  filter_upwards [(near_test x).eventually hf.eventually_analyticAt,
    (near_test x).eventually (hf.continuousAt.eventually hg.eventually_analyticAt)] with t h₁ h₂
  simp only [minor,comp_apply,T,p,fderiv_comp _ h₂.differentiableAt h₁.differentiableAt,ContinuousLinearMap.comp_assoc]

end ZilberPink.ComplexGerms.LocalBranch
