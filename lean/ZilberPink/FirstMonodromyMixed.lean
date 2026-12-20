import ZilberPink.FirstMonodromyLocal
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Differentiating a holomorphic fundamental matrix in the parameter. -/

namespace ZilberPink.Fuchsian.Infinitesimal

open DiskFlow Coordinates Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {A U : ℂ × ℂ → Mat r} {a x : ℂ}

def parameterDerivative (A : ℂ × ℂ → Mat r) (a x : ℂ) := fderiv ℂ A (a,x) (1,0)

theorem parameter_deriv (h : AnalyticAt ℂ A (a,x)) :
    HasDerivAt (fun w => A (w,x)) (parameterDerivative A a x) a :=
  h.differentiableAt.hasFDerivAt.comp_hasDerivAt a ((hasDerivAt_id' a).prodMk (hasDerivAt_const a x))

theorem analytic_parameterDerivative (h : AnalyticAt ℂ A (a,x)) :
    AnalyticAt ℂ (parameterDerivative A a) x := by
  let L := ContinuousLinearMap.apply ℂ (Mat r) ((1,0) : ℂ × ℂ)
  exact ((L.analyticAt _).comp h.fderiv).comp (analyticAt_const.prod analyticAt_id)

theorem family_jet (ha : AnalyticAt ℂ A (a,x)) (hu : AnalyticAt ℂ U (a,x))
    (he : ∀ᶠ p in 𝓝 (a,x), Fundamental (fun t => A (p.1,t)) (fun t => U (p.1,t)) p.2) :
    JetAt (fun t => A (a,t)) (parameterDerivative A a)
      (fun t => (U (a,t),parameterDerivative U a t)) x := by
  let L := fun v : ℂ × ℂ => ContinuousLinearMap.apply ℂ (Mat r) v
  have hd := hu.fderiv.differentiableAt.hasFDerivAt
  have h₁ := ((L (1,0)).hasFDerivAt.comp (a,x) hd).comp_hasDerivAt x
    ((hasDerivAt_const x a).prodMk (hasDerivAt_id' x))
  have h₂ := ((L (0,1)).hasFDerivAt.comp (a,x) hd).comp_hasDerivAt a
    ((hasDerivAt_id' a).prodMk (hasDerivAt_const a x))
  let H := fun w => fderiv ℂ U (w,x) (0,1)
  change HasDerivAt H (fderiv ℂ (fderiv ℂ U) (a,x) (1,0) (0,1)) a at h₂
  have hs : H =ᶠ[𝓝 a] fun w => A (w,x)*U (w,x) := by
    have hc : ContinuousAt (fun w => (w,x)) a := continuousAt_id.prodMk continuousAt_const
    filter_upwards [hc.eventually he,hc.eventually hu.eventually_analyticAt] with w hw hh
    exact (hh.differentiableAt.hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_const x w).prodMk (hasDerivAt_id' x))).unique hw.2
  have ht := h₂.unique (((parameter_deriv ha).fun_mul (parameter_deriv hu)).congr_of_eventuallyEq hs)
  have hk := second_derivative_symmetric_of_eventually
    (hu.eventually_analyticAt.mono fun _ h => h.differentiableAt.hasFDerivAt) hd (0,1) (1,0)
  refine ⟨he.self_of_nhds,h₁.congr_deriv ?_⟩
  exact hk.trans (ht.trans (add_comm _ _))

end
end ZilberPink.Fuchsian.Infinitesimal
