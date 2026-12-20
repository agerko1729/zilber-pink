import ZilberPink.ModularDescentNormalize

/-!
# Using an algebraic modular value as the local coordinate on a complex punctured line
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates Fuchsian OrbitDescent.Jet Matrix AffineLine ModularDescent FilteredLine.LineJet
open scoped MatrixGroups Matrix.Norms.Frobenius
namespace EllipticMotion
variable {P : Finset ℂ} (U : UpperCharts (model P)) {x : ℂ}

private theorem inverse_at {f : ℂ → ℂ} (hf : AnalyticAt ℂ f x) (hd : deriv f x ≠ 0) :
    ∃ K : ℂ → ℂ, AnalyticAt ℂ K (f x) ∧ K (f x) = x ∧
      (∀ᶠ t in 𝓝 x, K (f t) = t) ∧ ∀ᶠ t in 𝓝 (f x), f (K t) = t := by
  have h := hf.hasStrictDerivAt.eventually_left_inverse hd
  exact ⟨_,hf.analyticAt_localInverse hd,h.self_of_nhds,h,hf.hasStrictDerivAt.eventually_right_inverse hd⟩

theorem exists_algebraic_value (hn : ¬ ∃ c, ∀ z, U.jValue z = c) :
    ∃ x : PathCover.punctured P, IsAlgebraic ℚ (modularFunction U x.val) ∧ deriv (modularFunction U) x.val ≠ 0 := by
  obtain ⟨y,_,hd⟩ := exists_ordinary U hn
  have ha := analytic_modularFunction U _ y.property
  obtain ⟨K,hK,h₀,_,he⟩ := inverse_at ha hd
  have ht := hK.continuousAt.tendsto
  rw [h₀] at ht
  have hh := ((PathCover.isOpen_punctured P).eventually_mem y.property).and (ha.deriv.continuousAt.eventually_ne hd)
  obtain ⟨u,⟨hu,hx,hv⟩,ha⟩ := Specialization.algebraic_near _ (he.and (ht.eventually hh))
  exact ⟨⟨K u,hx⟩,hu.symm ▸ ha,hv⟩

theorem parameter_at_value (hx : x ∉ P) (hd : deriv (modularFunction U) x ≠ 0) :
    let J := modularFunction U
    ∃ (T : SL(2,ℤ)) (f : ℂ → ℂ), AnalyticAt ℂ f 0 ∧ f 0 ∉ twice ∧
      deriv jInvariant (f 0) ≠ 0 ∧ deriv f 0 ≠ 0 ∧
      (∀ᶠ t in 𝓝 0, jInvariant (f t) = J x + t) ∧
      ∀ᶠ t in 𝓝 x, CM.frac T (U.value (PlaneVariation.line P x) (PlaneVariation.line P t)) =
        (Patch.pick (f 0)).value (f (J t-J x)) := by
  let J := modularFunction U
  have hj := analytic_modularFunction U x hx
  obtain ⟨K,hK,h₀,hl,hr⟩ := inverse_at hj hd
  obtain ⟨T,i,g,hg,hi,hi',he⟩ := line_parameter U hx
  let L := fun t : ℂ => K (J x+t)
  have hL : AnalyticAt ℂ L 0 := hK.comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero _)
  have hL₀ : L 0 = x := (congrArg K (add_zero _)).trans h₀
  let f := g ∘ L
  have hf : AnalyticAt ℂ f 0 := hg.comp_of_eq hL hL₀
  have hf₀ : f 0 = g x := congrArg g hL₀
  have hz : f 0 ∉ twice := by rw [hf₀];simpa [twice] using avoids hi
  have ht := hL.continuousAt.tendsto
  rw [hL₀] at ht
  have hu : jInvariant ∘ f =ᶠ[𝓝 0] fun t => J x+t := by
    filter_upwards [ht.eventually he,(translate (J x)).eventually hr] with t he hr
    exact he.2.symm.trans hr
  have hc := ((analytic_invariant hz).differentiableAt.hasDerivAt.comp 0 hf.differentiableAt.hasDerivAt).deriv
  rw [hu.deriv_eq,((hasDerivAt_id' (0:ℂ)).const_add (J x)).deriv] at hc
  obtain ⟨hv,hw⟩ := mul_ne_zero_iff.mp (hc ▸ one_ne_zero)
  refine ⟨T,f,hf,hz,hv,hw,hu,?_⟩
  rw [hf₀,← hi']
  filter_upwards [he,hl] with t he hl
  have h : f (J t - J x) = g t := by
    change g (K (J x+(J t-J x))) = g t
    rw [add_sub_cancel,show K (J t) = t from hl]
  rw [h];exact he.1
end EllipticMotion
end
end ZilberPink.Legendre
