import ZilberPink.ConstantRank

/-!
# Product coordinates on the fibers at a local maximum of rank
-/

namespace ZilberPink.ConstantRank

open Filter Module Function
open scoped Topology
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {f : E → F} {x : E}

/-- In a local analytic product chart, two points have equal f-value
exactly when their first coordinates agree. The vertical directions
correspond exactly to the kernel of the differential. -/
def ProductChart (f : E → F) (x : E) :=
  let U := (fderiv ℂ f x).toLinearMap.range
  let V := (fderiv ℂ f x).toLinearMap.ker
  ∃ (P : F →L[ℂ] U) (K : E →L[ℂ] V) (L : U × V → E) (G : U → F),
    let J := fun y => (P (f y), K y)
    AnalyticAt ℂ J x ∧ AnalyticAt ℂ L (J x) ∧
      (∀ᶠ y in 𝓝 x, L (J y) = y) ∧ (∀ᶠ z in 𝓝 (J x), J (L z) = z) ∧
      AnalyticAt ℂ G (P (f x)) ∧ (∀ᶠ y in 𝓝 x, G (P (f y)) = f y) ∧
      (∀ᶠ y in 𝓝 x, (P.comp (fderiv ℂ f y)).toLinearMap.ker = (fderiv ℂ f y).toLinearMap.ker)

theorem product_chart (hf : AnalyticAt ℂ f x)
    (hr : ∀ᶠ y in 𝓝 x, finrank ℂ (fderiv ℂ f y).toLinearMap.range ≤
      finrank ℂ (fderiv ℂ f x).toLinearMap.range) : ProductChart f x := by
  haveI := FiniteDimensional.complete ℂ F
  haveI := FiniteDimensional.complete ℂ E
  let D := fderiv ℂ f x
  let U := D.toLinearMap.range
  let V := D.toLinearMap.ker
  obtain ⟨P,g,hg,he,_,hh⟩ := exists_slice hf hr
  let G := f ∘ g
  have hG : AnalyticAt ℂ G (P (f x)) := hf.comp_of_eq hg he
  have hk : ∀ᶠ y in 𝓝 x, (P.comp (fderiv ℂ f y)).toLinearMap.ker = (fderiv ℂ f y).toLinearMap.ker := by
    have hP := ((P.analyticAt _).comp hf).continuousAt
    filter_upwards [eventually_eventually_nhds.mpr hh,hf.eventually_analyticAt,
      hP.eventually hG.eventually_analyticAt] with y hy ha hb
    have hc : f =ᶠ[𝓝 y] G ∘ P ∘ f := hy
    have hd := (hb.differentiableAt.hasFDerivAt.comp y
      (P.hasFDerivAt.comp y ha.differentiableAt.hasFDerivAt)).congr_of_eventuallyEq hc
    ext v
    change P (fderiv ℂ f y v) = 0 ↔ fderiv ℂ f y v = 0
    constructor
    · intro h
      rw [hd.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,h,map_zero]
    intro h
    rw [h,map_zero]
  let K := LinearMap.toContinuousLinearMap V.subtype.leftInverse
  let T := (P.comp D).prod K
  have hK (t : V) : K t = t := LinearMap.leftInverse_apply_of_inj V.ker_subtype t
  have hi : Injective T.toLinearMap := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    have hv' : v ∈ (P.comp (fderiv ℂ f x)).toLinearMap.ker := congrArg Prod.fst hv
    rw [hk.self_of_nhds] at hv'
    have ht : K v = 0 := congrArg Prod.snd hv
    exact congrArg Subtype.val ((hK ⟨v,hv'⟩).symm.trans ht)
  have hd : finrank ℂ E = finrank ℂ (U × V) := by rw [finrank_prod,D.toLinearMap.finrank_range_add_finrank_ker]
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi
  let e := (LinearEquiv.ofBijective T.toLinearMap ⟨hi,hs⟩).toContinuousLinearEquiv
  let J : E → U × V := fun y => (P (f y), K y)
  have hJ : AnalyticAt ℂ J x := ((P.analyticAt _).comp hf).prod (K.analyticAt x)
  have hD : HasStrictFDerivAt J e.toContinuousLinearMap x :=
    (P.hasStrictFDerivAt.comp x hf.hasStrictFDerivAt).prodMk K.hasStrictFDerivAt
  let L := hD.localInverse J e x
  have hL : AnalyticAt ℂ L (J x) :=
    (hD.toOpenPartialHomeomorph J).analyticAt_symm' hD.mem_toOpenPartialHomeomorph_source hJ hD.hasFDerivAt.fderiv
  exact ⟨P,K,L,G,hJ,hL,hD.eventually_left_inverse,hD.eventually_right_inverse,hG,hh.symm,hk⟩

end
end ZilberPink.ConstantRank
