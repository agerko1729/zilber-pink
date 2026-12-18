import ZilberPink.RegularGerm

/-!
# Coordinates on the image of a holomorphic retraction

The derivative at a fixed point is a projection. A local
change of variables identifies the fixed-point germ with
the range of that projection.
-/

namespace ZilberPink.ComplexGerms

open Coordinates Filter Module
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {x : E} {S : Set E} {g : E → E}

theorem exists_regularAt_of_retraction (hx : x ∈ S) (hg : AnalyticAt ℂ g x)
    (he : ∀ᶠ y in 𝓝 x, g y ∈ S ∧ (y ∈ S → g y = y)) :
    ∃ k, RegularAt S x k := by
  letI := FiniteDimensional.complete ℂ E
  let D := fderiv ℂ g x
  have h₀ : g x = x := he.self_of_nhds.2 hx
  have ht : Tendsto g (𝓝 x) (𝓝 x) := by simpa only [h₀] using hg.continuousAt.tendsto
  have hgg : g ∘ g =ᶠ[𝓝 x] g := (he.and (ht.eventually he)).mono fun _ h => h.2.2 h.1.1
  have hDD : D.comp D = D := by
    have h := fderiv_comp x (h₀.symm ▸ hg.differentiableAt) hg.differentiableAt
    rw [hgg.fderiv_eq, h₀] at h
    exact h.symm
  have hD (y : E) : D (D y) = D y := DFunLike.congr_fun hDD y
  let I := ContinuousLinearEquiv.refl ℂ E
  let A := I.toContinuousLinearMap - D
  let J := fun y => D (g y) + A (y - g y)
  have hJ : AnalyticAt ℂ J x :=
    ((D.analyticAt _).comp hg).add ((A.analyticAt _).comp (analyticAt_id.sub hg))
  have hJ' : HasStrictFDerivAt J I.toContinuousLinearMap x := by
    have hh : D.comp D + A.comp A = I.toContinuousLinearMap := by
      ext y
      change D (D y) + (y - D y - D (y - D y)) = y
      rw [map_sub, hD, sub_self, sub_zero, add_sub_cancel]
    rw [← hh]
    exact (D.hasStrictFDerivAt.comp x hg.hasStrictFDerivAt).add
      (A.hasStrictFDerivAt.comp x ((hasStrictFDerivAt_id x).sub hg.hasStrictFDerivAt))
  have hJx : J x = D x := by simp only [J, h₀, sub_self, map_zero, add_zero]
  let K := hJ'.localInverse J I x
  have hK : AnalyticAt ℂ K (J x) :=
    (hJ'.toOpenPartialHomeomorph J).analyticAt_symm' hJ'.mem_toOpenPartialHomeomorph_source
      hJ hJ'.hasFDerivAt.fderiv
  let V := D.toLinearMap.range
  let k := finrank ℂ V
  let e := (finBasis ℂ V).equivFun.toContinuousLinearEquiv
  let L : Vec k →L[ℂ] E := V.subtypeL.comp e.symm.toContinuousLinearMap
  let P : E →L[ℂ] Vec k := e.toContinuousLinearMap.comp
    (LinearMap.toContinuousLinearMap D.toLinearMap.rangeRestrict)
  have hLP (y : E) : L (P y) = D y := congrArg Subtype.val (e.symm_apply_apply _)
  have hPL (t : Vec k) : P (L t) = t := by
    have hv : D.toLinearMap.rangeRestrict (L t) = e.symm t := by
      refine Subtype.ext ?_
      change D (e.symm t).val = (e.symm t).val
      obtain ⟨y, hy⟩ := (e.symm t).property
      rw [← hy]
      exact hD y
    exact (congrArg e hv).trans (e.apply_symm_apply t)
  have hPD (y : E) : P (D y) = P y := by rw [← hLP, hPL]
  have hPJ (y : E) : P (J y) = P (g y) := by
    change P (D (g y) + ((y - g y) - D (y - g y))) = P (g y)
    rw [map_add, map_sub, hPD, hPD, sub_self, add_zero]
  let B := fun t => J x + L t
  have hB : AnalyticAt ℂ B 0 := analyticAt_const.add (L.analyticAt 0)
  have hB₀ : B 0 = J x := by simp [B]
  let T := K ∘ B
  have hT := hK.comp_of_eq hB hB₀
  have hT₀ : T 0 = x := (congrArg K hB₀).trans hJ'.localInverse_apply_image
  let q := fun y => P (y - x)
  have hq : AnalyticAt ℂ q x := (P.analyticAt _).comp (analyticAt_id.sub analyticAt_const)
  refine ⟨k, g ∘ T, q, hg.comp_of_eq hT hT₀, hq, (congrArg g hT₀).trans h₀, ?_, ?_⟩
  · have ht : Tendsto T (𝓝 0) (𝓝 x) := hT₀ ▸ hT.continuousAt.tendsto
    have hb : Tendsto B (𝓝 0) (𝓝 (J x)) := hB₀ ▸ hB.continuousAt.tendsto
    filter_upwards [ht.eventually he, hb.eventually hJ'.eventually_right_inverse] with t ht hb
    refine ⟨ht.1, ?_⟩
    change P (g (T t) - x) = t
    change J (T t) = J x + L t at hb
    rw [map_sub, ← hPJ, hb, map_add, hPL, hJx, hPD, add_sub_cancel_left]
  · filter_upwards [he, hJ'.eventually_left_inverse] with y he hi hy
    have hJY : J y = D y := by simp only [J, he.2 hy, sub_self, map_zero, add_zero]
    change g (K (J x + L (P (y - x)))) = y
    rw [hJx, hLP, map_sub, add_sub_cancel, ← hJY]
    exact (congrArg g hi).trans (he.2 hy)

end ZilberPink.ComplexGerms
