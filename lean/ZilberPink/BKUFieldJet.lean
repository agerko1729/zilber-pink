import ZilberPink.RegularDerivative
import ZilberPink.CoefficientMotionTangent
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Propagating arithmetic relations along a holomorphic tuple

Differentiation of a regular germ along a tangent to the arithmetic
relations agrees with applying a field derivation at the center.
When coordinate differentiation preserves regularity, any regular
germ vanishing there has all its Taylor coefficients zero.
-/

namespace ZilberPink.Coordinates

open Filter MvPolynomial Specialization
open scoped Topology
noncomputable section

variable {m n : ℕ} {z : Vec m → Vec n} {f : Vec m → ℂ}

/-- Vanishing at the center propagates to a holomorphic germ in any
family of functions closed under the coordinate derivatives. -/
theorem eventually_zero_of_partials {S : Set (Vec m → ℂ)} (h₀ : ∀ f ∈ S, f 0 = 0)
    (hd : ∀ f ∈ S, ∀ i, (fun t => fderiv ℂ f t (Pi.single i 1)) ∈ S)
    (hf : f ∈ S) (ha : AnalyticAt ℂ f 0) : ∀ᶠ t in 𝓝 0, f t = 0 := by
  have hall (k : ℕ) : iteratedFDeriv ℂ k f 0 = 0 := by
    induction k generalizing f with
    | zero =>
      ext v
      simp [h₀ f hf]
    | succ k ih =>
      ext v
      rw [iteratedFDeriv_succ_apply_right]
      let l := iteratedFDeriv ℂ k (fderiv ℂ f) 0 (Fin.init v)
      have he : l.toLinearMap = 0 := by
        apply (Pi.basisFun ℂ (Fin m)).ext
        intro i
        rw [Pi.basisFun_apply]
        let e : (Vec m →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ (Pi.single i 1)
        have hi : iteratedFDeriv ℂ k (e ∘ fderiv ℂ f) 0 = 0 :=
          ih (hd f hf i) ((e.analyticAt _).comp ha.fderiv)
        rw [e.iteratedFDeriv_comp_left (ha.fderiv.contDiffAt : ContDiffAt ℂ k (fderiv ℂ f) 0) le_rfl] at hi
        exact DFunLike.congr_fun hi (Fin.init v)
      exact DFunLike.congr_fun he (v (Fin.last k))
  obtain ⟨p,r,hp⟩ := ha
  filter_upwards [Metric.eball_mem_nhds (0 : Vec m) hp.r_pos] with t ht
  simpa only [hall,ContinuousMultilinearMap.zero_apply,smul_zero,tsum_zero,zero_add] using
    (hp.hasSum_iteratedFDeriv ht).tsum_eq.symm

namespace RegularOverAlgebraics

/-- A field derivation agreeing with a direction on the tuple agrees
on all its regular germs, without any continuity of the derivation. -/
theorem derivation_eq_fderiv (hf : RegularOverAlgebraics z f) (hz : AnalyticAt ℂ z 0)
    {δ : ArithmeticDerivation} {v : Vec m} (he : ArithmeticDerivation.evaluate (z 0) δ = fderiv ℂ z 0 v) :
    δ (f 0) = fderiv ℂ f 0 v := by
  have ha := hf.analyticAt hz
  obtain ⟨p,q,h⟩ := hf
  let P := fun (p : MvPolynomial (Fin n) (algebraicClosure ℚ ℂ)) (y : Vec n) =>
    eval y (p.map (algebraMap (algebraicClosure ℚ ℂ) ℂ))
  have hp (p) : AnalyticAt ℂ (P p) (z 0) := AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp analyticAt_id) _
  have ht (p) : fderiv ℂ (P p ∘ z) 0 v = δ (P p (z 0)) := by
    rw [fderiv_comp _ (hp p).differentiableAt hz.differentiableAt,ContinuousLinearMap.comp_apply,←he]
    exact ArithmeticDerivation.polynomial_differential _ _ _
  have hq : P q (z 0) ≠ 0 := by simpa only [P,eval_map] using h.self_of_nhds.1
  have hh : (fun t => f t * (P q ∘ z) t) =ᶠ[𝓝 0] P p ∘ z := by
    filter_upwards [h] with t h
    simpa only [P,Function.comp_apply,eval_map] using (eq_div_iff h.1).mp h.2
  have hh₀ : f 0 * P q (z 0) = P p (z 0) := hh.self_of_nhds
  have hh' := hh.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_fun_mul ha.differentiableAt ((hp q).comp hz).differentiableAt] at hh'
  have hh'' : f 0 * fderiv ℂ (P q ∘ z) 0 v + P q (z 0) * fderiv ℂ f 0 v =
      fderiv ℂ (P p ∘ z) 0 v := DFunLike.congr_fun hh' v
  rw [ht,ht,←hh₀,δ.leibniz] at hh''
  exact mul_left_cancel₀ hq (add_left_cancel hh''.symm)

theorem fderiv_zero_of_tangent (hf : RegularOverAlgebraics z f) (hz : AnalyticAt ℂ z 0)
    {v : Vec m} (ht : fderiv ℂ z 0 v ∈ relationTangent (z 0)) (h₀ : f 0 = 0) :
    fderiv ℂ f 0 v = 0 := by
  rw [←ArithmeticDerivation.range_evaluate] at ht
  obtain ⟨δ,he⟩ := ht
  rw [←hf.derivation_eq_fderiv hz he,h₀,map_zero]

theorem eventually_zero_of_tangent (hf : RegularOverAlgebraics z f) (hz : AnalyticAt ℂ z 0)
    (hd : ∀ i j, RegularOverAlgebraics z (fun t => fderiv ℂ z t (Pi.single i 1) j))
    (ht : ∀ i, fderiv ℂ z 0 (Pi.single i 1) ∈ relationTangent (z 0)) (h₀ : f 0 = 0) :
    ∀ᶠ t in 𝓝 0, f t = 0 := by
  let S : Set (Vec m → ℂ) := {g | RegularOverAlgebraics z g ∧ g 0 = 0}
  refine eventually_zero_of_partials (S := S) (fun _ h => h.2) ?_ ⟨hf,h₀⟩ (hf.analyticAt hz)
  rintro g ⟨hg,hg₀⟩ i
  exact ⟨hg.directional hz (hd i),hg.fderiv_zero_of_tangent hz (ht i) hg₀⟩

end RegularOverAlgebraics

theorem algebraicRelationsPersist_of_tangent (hz : AnalyticAt ℂ z 0)
    (hd : ∀ i j, RegularOverAlgebraics z (fun t => fderiv ℂ z t (Pi.single i 1) j))
    (ht : ∀ i, fderiv ℂ z 0 (Pi.single i 1) ∈ relationTangent (z 0)) :
    AlgebraicRelationsPersist z :=
  fun p hp => (RegularOverAlgebraics.polynomial p).eventually_zero_of_tangent hz hd ht hp

end
end ZilberPink.Coordinates
