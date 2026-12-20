import ZilberPink.RiemannArithmeticLoops
import ZilberPink.AAICompletion

/-! Base change of a covering and the resulting action on its fibers. -/

namespace ZilberPink.RiemannCover

open PathCover Set Function Filter
open scoped Topology
noncomputable section

namespace BaseChange

variable {X Y E : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace E]
    (f : C(X,Y)) (p : E → Y)

abbrev Space := {t : X × E // p t.2 = f t.1}
def proj (t : Space f p) : X := t.val.1
def sheet (t : Space f p) : E := t.val.2

theorem continuous_proj : Continuous (proj f p) := continuous_fst.comp continuous_subtype_val
theorem continuous_sheet : Continuous (sheet f p) := continuous_snd.comp continuous_subtype_val

def layer (x : X) : (proj f p ⁻¹' {x}) ≃ (p ⁻¹' {f x}) where
  toFun u := ⟨sheet f p u.val,u.val.property.trans (congrArg f u.property)⟩
  invFun v := ⟨⟨(x,v.val),v.property⟩,rfl⟩
  left_inv u := Subtype.ext (Subtype.ext (Prod.ext u.property.symm rfl))
  right_inv _ := rfl

variable {p}

theorem cover (hp : IsCoveringMap p) : IsCoveringMap (proj f p) := by
  intro x
  let I := p ⁻¹' {f x}
  obtain ⟨hI,U,hx,ho,_,H,hH⟩ := hp (f x)
  let V := f ⁻¹' U
  let W := proj f p ⁻¹' V
  let a (z : W) : V := ⟨proj f p z.val,z.property⟩
  let b (z : W) : p ⁻¹' U := ⟨sheet f p z.val,by
    change p z.val.val.2 ∈ U
    rw [z.val.property]
    exact z.property⟩
  let g (t : V × I) : U × I := (⟨f t.1.val,t.1.property⟩,t.2)
  let k (t : V × I) : W := ⟨⟨(t.1.val,(H.symm (g t)).val),by
    rw [← hH,H.apply_symm_apply]⟩,t.1.property⟩
  have hc : Continuous g := ((f.continuous.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk continuous_snd
  let T : W ≃ₜ V × I := {
    toFun := fun z => (a z,(H (b z)).2)
    invFun := k
    left_inv := fun z => by
      have he : g (a z,(H (b z)).2) = H (b z) :=
        Prod.ext (Subtype.ext (z.val.property.symm.trans (hH (b z)).symm)) rfl
      refine Subtype.ext (Subtype.ext (Prod.ext rfl ?_))
      change (H.symm (g (a z,(H (b z)).2))).val = _
      rw [he,H.symm_apply_apply]
      rfl
    right_inv := fun t => by
      refine Prod.ext rfl ?_
      change (H (H.symm (g t))).2 = _
      rw [H.apply_symm_apply]
    continuous_toFun := (((continuous_proj f p).comp continuous_subtype_val).subtype_mk _).prodMk
      (continuous_snd.comp (H.continuous.comp (((continuous_sheet f p).comp continuous_subtype_val).subtype_mk _)))
    continuous_invFun := (((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp (H.symm.continuous.comp hc))).subtype_mk _).subtype_mk _ }
  exact (show IsEvenlyCovered (proj f p) x I from
    ⟨hI,V,hx,ho.preimage f.continuous,(ho.preimage f.continuous).preimage (continuous_proj f p),T,fun _ => rfl⟩).to_isEvenlyCovered_preimage

theorem monodromy (hp : IsCoveringMap p) {x : X} (v : proj f p ⁻¹' {x}) (α : FundamentalGroup X x) :
    layer f p x ((cover f hp).monodromy α.toPath v) =
      hp.monodromy ((FundamentalGroup.map f x) α).toPath (layer f p x v) := by
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective α.toPath
  change FundamentalGroup.fromPath (.mk γ) = α at hγ
  subst α
  let L := (cover f hp).liftPath γ v.val (γ.source.trans v.property.symm)
  let K : C(unitInterval,E) := ⟨sheet f p ∘ L,(continuous_sheet f p).comp L.continuous⟩
  let w := layer f p x v
  let δ := γ.map f.continuous
  have h : K = hp.liftPath δ w.val (δ.source.trans w.property.symm) := by
    apply (hp.eq_liftPath_iff' _).mpr
    refine ⟨funext fun t => (L t).property.trans ?_,?_⟩
    · exact congrArg f (congrFun ((cover f hp).liftPath_lifts γ v.val _) t)
    · exact congrArg (sheet f p) ((cover f hp).liftPath_zero ..)
  exact Subtype.ext (DFunLike.congr_fun h 1)

end BaseChange

end
end ZilberPink.RiemannCover
