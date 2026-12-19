import ZilberPink.ABJOrder
import ZilberPink.ABJLocal
import ZilberPink.ABJGroup
import ZilberPink.ABFTest

/-!
# Full rank bounds the largest jet order

When testing a point group, every nonzero polynomial
function of degree at most l has order at most a fixed
multiple of l after pullback along a map of full rank.
This uses no arithmetic estimate on the local frames.
-/

namespace ZilberPink.Coordinates.Jets

open Filter Module MvPolynomial
open scoped Topology
noncomputable section

open Asymptotics
open scoped Matrix.Norms.Frobenius

variable {r k : ℕ} {w : ℤ} {a : Fin r → ℤ} {B : Mat r}
    {φ : Vec k → Mat r}

theorem CurveBound.differentiable {D : Polynomial ℂ} {m : ℕ} {f : ℂ → Mat r}
    (hf : CurveBound D m (EndHodge.pack ∘ f)) (h₀ : D.eval 0 ≠ 0) : DifferentiableAt ℂ f 0 := by
  let U := (EndHodge.unpackEquiv r).toContinuousLinearEquiv
  have h : DifferentiableAt ℂ (EndHodge.pack ∘ f) 0 := by
    apply differentiableAt_pi.mpr
    intro i
    obtain ⟨p,_,he⟩ := hf.2 i
    refine (p.differentiableAt.div D.differentiableAt h₀).congr_of_eventuallyEq ?_
    exact (D.continuous.continuousAt.eventually_ne h₀).mono fun t ht => (eq_div_iff ht).mpr (he t ht).symm
  rw [show f = U ∘ (EndHodge.pack ∘ f) from funext fun t => (U.apply_symm_apply (f t)).symm]
  exact U.differentiableAt.comp _ h

theorem vanishing_eq_bot_of_rank (hB : B.det ≠ 0) (hφ : ∀ᶠ t in 𝓝 0, φ t ∈ pointGroup w a B)
    (ha : AnalyticAt ℂ φ 0)
    (hr : finrank ℂ (lieSpace (rational_pointGroup w a B hB)) ≤ finrank ℂ (fderiv ℂ φ 0).toLinearMap.range)
    (l : ℕ) :
    vanishing (pullback (pointGroup w a B) l φ) (l * pathDegree w a (r*r) + 1) = ⊥ := by
  let G := pointGroup w a B
  let m := l * pathDegree w a (r*r) + 1
  obtain ⟨F,hF,hF₀,hsec⟩ := section_of_full_rank (rational_pointGroup w a B hB) hφ ha hr
  refine bot_unique fun p hp => ?_
  obtain ⟨q,hq,he⟩ := exists_polynomial G p
  have hz : ∀ T ∈ G, eval (EndHodge.pack T) q = 0 := by
    apply curve_test_pointGroup w a hB
    intro D f h₀ h₁ hf hmem hf₀
    apply hf.zero_of_order h₀ h₁ hq
    let K := F ∘ f
    have hd := hf.differentiable h₀
    have hK : DifferentiableAt ℂ K 0 := (hf₀.symm ▸ hF.differentiableAt).comp 0 hd
    have hK₀ : K 0 = 0 := (congrArg F hf₀).trans hF₀
    have ht : Tendsto K (𝓝 0) (𝓝 0) := by simpa only [hK₀] using hK.continuousAt.tendsto
    have hk : (fun t => ‖K t‖) =O[𝓝 (0 : ℂ)] fun t => ‖t‖ := by
      simpa only [hK₀,sub_zero] using hK.isBigO_sub.norm_left.norm_right
    have hb : (pullback G l φ p ∘ K) =ᶠ[𝓝 (0 : ℂ)] fun t => eval (EndHodge.pack (f t)) q := by
      filter_upwards [(hf₀ ▸ hd.continuousAt.tendsto).eventually hsec,
        D.continuous.continuousAt.eventually_ne h₀] with t hs ht
      have hh := hmem t ht
      have hv : (φ (K t))⁻¹ * φ 0 = f t := hs hh
      have hj : (φ (K t))⁻¹ * φ 0 ∈ G := hv.symm ▸ hh
      exact (pullback_apply G l φ p (K t) hj).trans
        ((congrArg p.val (Subtype.ext hv)).trans (he ⟨f t,hh⟩).symm)
    exact (((mem_vanishing.mp hp).comp_tendsto ht).trans (hk.pow m)).congr' hb .rfl
  change p = 0
  exact Subtype.ext (funext fun T => (he T).symm.trans (hz _ T.property))

end
end ZilberPink.Coordinates.Jets
