import ZilberPink.BKUAnchorSpreadOpen
import ZilberPink.SpreadRange

/-!
# A common spread for the smooth pieces of conjugate subvarieties

Every fiber over a conjugate of the distinguished parameter is the
image of a regular map from the corresponding smooth piece. In
particular this parametrization includes the conjugate marked point.
The field action is used on points and Zariski closed sets only.
-/

namespace ZilberPink.Coordinates.AnchorSpread

open Set Function ProjectiveModel
noncomputable section

variable {B : ModelObj} (hb : B.M.StableOverAlgebraics) (Y : Subvariety B.X)
    (y : (piece B Y).B.X)

private theorem exists_map :
    ∃ (D : Spread.Data (piece B Y).B y) (k : D.S.obj.X → B.X),
      D.S.obj.M.RegularInCharts B.M k ∧ k ∘ D.incl = (piece B Y).val ∧
      (∀ σ t, k (D.S.stable.act σ t) = hb.act σ (k t)) ∧
      ∀ t, B.intoAmbient (k t) = D.pointed.ambient t := by
  let A := (piece B Y).B
  have he : B.intoAmbient ∘ (piece B Y).val = A.intoAmbient := rfl
  obtain ⟨D,hD⟩ := Spread.exists_data_over (A := A) (z := y) B.intoAmbient_coordinates hb he
  have hh (t : D.S.obj.X) : D.pointed.ambient t ∈ range B.intoAmbient :=
    hD t.val ⟨t.property.1.1.1,D.Y_subset t.property.2⟩
  choose k hk using hh
  have hu : B.intoAmbient ∘ k = D.pointed.ambient := funext hk
  refine ⟨D,k,B.intoAmbient_coordinates.regular_of_comp (hu.symm ▸ D.pointed.regular_ambient),
    funext fun t => B.isEmbedding_intoAmbient.injective ((hk (D.incl t)).trans (congrFun he t).symm),?_,hk⟩
  intro σ t
  apply B.isEmbedding_intoAmbient.injective
  rw [B.intoAmbient_coordinates.act_eq hb B.ambient_stable,hk,hk]
  change (D.S.val (D.S.stable.act σ t)).snd = A.ambient_stable.act σ (D.S.val t).snd
  rw [D.S.act_val]
  exact congrArg Product.snd (D.P.D.M.act_segre A.ambient.M D.P.stable A.ambient_stable σ (D.S.val t))

private theorem fiber {A : ModelObj} {z : A.X} (D : Spread.Data A z) (σ : ArithmeticAut) :
    D.S.stable.act σ '' range D.incl = D.p ⁻¹' {D.T.stable.act σ D.b} := by
  rw [D.range_incl]
  have he (u : D.S.obj.X) : D.p (D.S.stable.act σ u) = D.T.stable.act σ (D.p u) :=
    D.pointed.equivariant σ u
  apply Subset.antisymm
  · rintro _ ⟨u,hu,rfl⟩
    exact (he u).trans (congrArg (D.T.stable.act σ) hu)
  rintro t ht
  obtain ⟨u,rfl⟩ := (D.S.stable.act σ).surjective t
  exact ⟨u,(D.T.stable.act σ).injective ((he u).symm.trans ht),rfl⟩

theorem exists_spread :
    ∃ (D : Spread.Data (piece B Y).B y) (k : D.S.obj.X → B.X),
      D.S.obj.M.RegularInCharts B.M k ∧ k ∘ D.incl = (piece B Y).val ∧
      (∀ σ t, k (D.S.stable.act σ t) = hb.act σ (k t)) ∧
      ∀ σ : ArithmeticAut,
        let A := piece B (subvarietyAction (hb.act σ) Y)
        ∃ (j : A.B.X → D.S.obj.X) (b : A.B.X),
          A.B.M.RegularInCharts D.S.obj.M j ∧ k ∘ j = A.val ∧
          (∀ t, D.p (j t) = D.T.stable.act σ D.b) ∧
          j b = D.S.stable.act σ (D.incl y) ∧ range j = D.p ⁻¹' {D.T.stable.act σ D.b} := by
  obtain ⟨D,k,hk,hky,he,ha⟩ := exists_map hb Y y
  refine ⟨D,k,hk,hky,he,fun σ => ?_⟩
  let A := piece B (subvarietyAction (hb.act σ) Y)
  let c := D.T.stable.act σ D.b
  let S := D.p ⁻¹' {c}
  have hs : k '' S = range A.val := by
    change k '' (D.p ⁻¹' {D.T.stable.act σ D.b}) = _
    rw [← fiber D σ,← image_comp,show k ∘ D.S.stable.act σ = hb.act σ ∘ k from funext (he σ),
      image_comp,← range_comp,hky,image_range hb Y σ]
  have hi : InjOn k S := by
    intro u hu v hv h
    have he' : D.p u = D.p v := (show D.p u = c from hu).trans hv.symm
    apply D.S.val_injective
    exact Product.ext (congrArg D.T.val he') ((ha u).symm.trans ((congrArg B.intoAmbient h).trans (ha v)))
  have hj (t : A.B.X) : ∃ u ∈ S, k u = A.val t := hs.symm.subset (mem_range_self t)
  choose j hj' hkj using hj
  have hr : range j = S := by
    refine (range_subset_iff.mpr hj').antisymm ?_
    intro u hu
    obtain ⟨v,hv⟩ := hs.subset (mem_image_of_mem _ hu)
    exact ⟨v,hi (hj' v) hu ((hkj v).trans hv)⟩
  obtain ⟨b,hb'⟩ := hr.symm.subset ((fiber D σ).subset (mem_image_of_mem _ (mem_range_self y)))
  refine ⟨j,b,?_,funext hkj,hj',hb',hr⟩
  apply D.S.regular_of_val
  have hval : D.S.val ∘ j = fun t => Product.mk (D.T.val c) (B.intoAmbient (A.val t)) := by
    funext t
    exact Product.ext (congrArg D.T.val (hj' t)) ((ha (j t)).symm.trans (congrArg B.intoAmbient (hkj t)))
  rw [hval]
  exact (A.B.M.regular_const D.P.D.M (D.T.val c)).segreMk (B.regular_intoAmbient.comp A.regular)

end
end ZilberPink.Coordinates.AnchorSpread
