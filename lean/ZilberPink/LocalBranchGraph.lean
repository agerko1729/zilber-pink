import ZilberPink.LocalBranchProbe
import ZilberPink.LocalBranchThick
import ZilberPink.LocalBranchCompose

/-!
# A projection attaining the smallest minor order is transverse to a graph

The statement also applies if the derivative of the original map
at the source point has rank strictly smaller than the graph dimension.
-/

namespace ZilberPink.ComplexGerms.LocalBranch

open Coordinates Filter Function
open scoped Topology
variable {d k n m : ℕ} {f : Vec d → Vec n} {x : Vec d}
    {P : Vec n →L[ℂ] Vec k} {A : Vec k →L[ℂ] Vec d} {v : Vec d}

/-- Local recovery of the map by holomorphic functions of k local observables. -/
def Graph (k : ℕ) (f : Vec d → Vec n) (x : Vec d) : Prop :=
  ∃ q : Vec n → Vec k, AnalyticAt ℂ q (f x) ∧ FactorsAt (q ∘ f) f x

private theorem split_order {ψ : Vec k → Vec n} {φ : Vec d → Vec k}
    (hφ : AnalyticAt ℂ φ x) (hψ : AnalyticAt ℂ ψ (φ x)) (he : f =ᶠ[𝓝 x] ψ ∘ φ)
    (ht : Thick k m φ x) (hm : analyticOrderAt (along f x P A v) 0 = (m:ℕ∞)) :
    Injective (P.comp (fderiv ℂ ψ (φ x))) := by
  let a := fun z : ℂ => x + z • v
  have ha : AnalyticAt ℂ a 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have ha₀ : a 0 = x := by simp [a]
  let D := fun z => det (P.comp (fderiv ℂ ψ (φ (a z))))
  have hD : AnalyticAt ℂ D 0 := (analytic_det _).comp
    (analytic_comp analyticAt_const ((hψ.fderiv.comp hφ).comp_of_eq ha ha₀))
  let B := along φ x (ContinuousLinearMap.id ℂ _) A v
  have hB : AnalyticAt ℂ B 0 := analytic_along _ A v (by simpa using hφ)
  have he' : along f x P A v =ᶠ[𝓝 0] D * B := by
    have hs : Tendsto a (𝓝 0) (𝓝 x) := ha₀ ▸ ha.continuousAt
    filter_upwards [hs.eventually he.eventually_nhds,hs.eventually hφ.eventually_analyticAt,
      hs.eventually (hφ.continuousAt.eventually hψ.eventually_analyticAt)] with z hz h₁ h₂
    change det ((P.comp (fderiv ℂ f (a z))).comp A) = _
    rw [Filter.EventuallyEq.fderiv_eq hz,fderiv_comp _ h₂.differentiableAt h₁.differentiableAt]
    let U := P.comp (fderiv ℂ ψ (φ (a z)))
    let V := (fderiv ℂ φ (a z)).comp A
    exact LinearMap.det_comp U.toLinearMap V.toLinearMap
  have hj : (m:ℕ∞) ≤ analyticOrderAt B 0 := (thick_iff hφ).mp ht _ A v
  rw [analyticOrderAt_congr he',analyticOrderAt_mul hD hB] at hm
  have ho : analyticOrderAt D 0 = 0 := by
    apply le_zero_iff.mp
    apply (ENat.add_le_add_iff_right (ENat.coe_ne_top m)).mp
    rw [zero_add]
    exact (add_le_add_right hj _).trans_eq hm
  have hh := hD.analyticOrderAt_eq_zero.mp ho
  apply det_ne.mp
  simpa only [D,ha₀] using hh

theorem Graph.transverse (hg : Graph k f x) (hf : AnalyticAt ℂ f x)
    (ht : Thick k m f x) (hm : analyticOrderAt (along f x P A v) 0 = (m:ℕ∞)) :
    FactorsAt (P ∘ f) f x := by
  obtain ⟨q,hq,ψ,hψ,he⟩ := hg
  let φ := q ∘ f
  have hφ : AnalyticAt ℂ φ x := hq.comp hf
  have hd := split_order hφ hψ he (ht.post hq hf) hm
  let D := P.comp (fderiv ℂ ψ (φ x))
  let e := (LinearEquiv.ofBijective D.toLinearMap ⟨hd,LinearMap.surjective_of_injective hd⟩).toContinuousLinearEquiv
  have H : HasStrictFDerivAt (P ∘ ψ) e.toContinuousLinearMap (φ x) := P.hasStrictFDerivAt.comp _ hψ.hasStrictFDerivAt
  let L := H.localInverse (P ∘ ψ) e (φ x)
  have hc : (P ∘ ψ) (φ x) = (P ∘ f) x := congrArg P he.self_of_nhds.symm
  have hL : AnalyticAt ℂ L ((P ∘ ψ) (φ x)) :=
    (H.toOpenPartialHomeomorph _).analyticAt_symm' H.mem_toOpenPartialHomeomorph_source
      ((P.analyticAt _).comp hψ) H.hasFDerivAt.fderiv
  refine ⟨ψ ∘ L,hc ▸ hψ.comp_of_eq hL H.localInverse_apply_image,?_⟩
  filter_upwards [he,hφ.continuousAt.eventually H.eventually_left_inverse] with y hy hy'
  change f y = ψ (L (P (f y)))
  rw [hy]
  exact congrArg ψ hy'.symm

end ZilberPink.ComplexGerms.LocalBranch
