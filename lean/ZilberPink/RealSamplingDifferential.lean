import ZilberPink.AAETangent

/-!
# Differentiating a real extremum on a totally real coordinate plane
-/

namespace ZilberPink.Precision.RealSampling

open Filter Coordinates
open scoped Topology
noncomputable section

variable {d : ℕ} {f : Vec d → ℂ} {x : Vec d}

theorem differential_zero (hx : star x = x) (hf : DifferentiableAt ℂ f x)
    (h : ∀ᶠ t in 𝓝 x, star t = t → star (f t) = f t ∧ (f t).re ≤ (f x).re) :
    fderiv ℂ f x = 0 := by
  have hb (k : Fin d) : fderiv ℂ f x (Pi.single k 1) = 0 := by
    let u : Vec d := Pi.single k 1
    have hu : star u = u := by
      funext i
      by_cases h : i = k <;> simp [u,h]
    let v := fun t : ℝ => x + t • u
    have hz : v 0 = x := by simp [v]
    have hv (t) : star (v t) = v t := by simp [v,hx,hu]
    have hd : HasDerivAt v u 0 := by
      simpa [v] using ((hasDerivAt_id (0:ℝ)).smul_const u).const_add x
    have hg := (hf.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq 0 hd hz.symm
    have ht : Tendsto v (𝓝 0) (𝓝 x) := by simpa only [hz] using hd.continuousAt.tendsto
    have he := (ht.eventually h).mono fun t hh => hh (hv t)
    have hr : IsLocalMax (Complex.reCLM ∘ (f ∘ v)) 0 := by
      change ∀ᶠ t in 𝓝 0, (f (v t)).re ≤ (f (v 0)).re
      rw [hz]
      exact he.mono fun _ h => h.2
    have hi : Complex.imCLM ∘ (f ∘ v) =ᶠ[𝓝 0] fun _ => (0:ℝ) := by
      filter_upwards [he] with t h
      have ht := congrArg Complex.im h.1
      change -(f (v t)).im = (f (v t)).im at ht
      change (f (v t)).im = 0
      linarith
    apply Complex.ext
    · exact hr.hasDerivAt_eq_zero (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hg)
    exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hg).unique
      ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq hi)
  have h : (fderiv ℂ f x).toLinearMap = 0 := (Pi.basisFun ℂ (Fin d)).ext fun k => by
    simpa [Pi.basisFun_apply] using hb k
  exact ContinuousLinearMap.coe_injective h

end
end ZilberPink.Precision.RealSampling
