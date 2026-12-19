import ZilberPink.YPRegion
import Mathlib.Topology.Covering.Basic

/-!
# Evenly covered neighborhoods of the path projection

The endpoint and the discrete label identify the
inverse image of a simply connected neighborhood
with a product.
-/

namespace ZilberPink.PathCover

open Set Filter
open scoped Topology

variable {X : Type*} [TopologicalSpace X] {z x : X}

namespace Region

variable (D : Region x)

theorem continuous_label : Continuous (fun p => (D.localEquiv z p).2) := by
  refine continuous_def.mpr fun S _ => ?_
  let A := {w : Total z | ∃ y : D.carrier, ∃ s ∈ S, ((D.localEquiv z).symm (y,s)).val = w}
  have ho : IsOpen A := by
    rintro _ ⟨y,s,hs,rfl⟩
    refine ⟨D.carrier,D.isOpen,y.property,fun t γ hγ => ?_⟩
    have ht : t ∈ D.carrier := hγ ⟨1,γ.target⟩
    exact ⟨⟨t,ht⟩,s,hs,(D.extend_section s y ⟨t,ht⟩ γ hγ).symm⟩
  have he : (fun p => (D.localEquiv z p).2) ⁻¹' S = Subtype.val ⁻¹' A := by
    ext p
    constructor
    · exact fun hp => ⟨(D.localEquiv z p).1,_,hp,congrArg Subtype.val ((D.localEquiv z).symm_apply_apply p)⟩
    rintro ⟨t,s,hs,he⟩
    have hh : (D.localEquiv z).symm (t,s) = p := Subtype.ext he
    change (D.localEquiv z p).2 ∈ S
    rw [← hh,Equiv.apply_symm_apply]
    exact hs
  rw [he]
  exact ho.preimage continuous_subtype_val

theorem continuous_inv (h : HasBasis X) : Continuous (D.localEquiv z).symm := by
  suffices hh : Continuous (fun p => ((D.localEquiv z).symm p).val) from hh.subtype_mk _
  refine continuous_def.mpr fun O ho => isOpen_iff_mem_nhds.mpr ?_
  rintro ⟨p,s⟩ hp
  obtain ⟨U,hu,hp',he⟩ := ho _ hp
  obtain ⟨V,hV,hvo,hpV,hvc⟩ := h _ (hu.inter D.isOpen) p.val ⟨hp',p.property⟩
  have h₁ : ∀ᶠ q : D.carrier × Fiber z x in 𝓝 (p,s), q.1.val ∈ V :=
    (continuous_subtype_val.comp continuous_fst).continuousAt.eventually (hvo.mem_nhds hpV)
  have h₂ : ∀ᶠ q : D.carrier × Fiber z x in 𝓝 (p,s), q.2 = s :=
    (continuous_snd.continuousAt (x := (p,s))).eventually ((isOpen_discrete {s}).mem_nhds (mem_singleton s))
  filter_upwards [h₁,h₂] with q hq hqs
  obtain ⟨γ,hγ⟩ := hvc.isPathConnected.joinedIn p.val hpV q.1.val hq
  have hr : range γ ⊆ U ∩ D.carrier := by rintro _ ⟨t,rfl⟩; exact hV (hγ t)
  have hm := he _ γ (hr.trans inter_subset_left)
  rw [D.extend_section s p q.1 γ (hr.trans inter_subset_right),← hqs] at hm
  exact hm

noncomputable def homeomorph (h : HasBasis X) (z : X) : D.domain z ≃ₜ D.carrier × Fiber z x where
  toEquiv := D.localEquiv z
  continuous_toFun := ((continuous_proj.comp continuous_subtype_val).subtype_mk _).prodMk D.continuous_label
  continuous_invFun := D.continuous_inv h

end Region

theorem isCoveringMap (h : HasBasis X) (z : X) : IsCoveringMap (Total.proj (z := z)) := by
  intro x
  obtain ⟨U,_,hu,hx,hs⟩ := h univ isOpen_univ x (mem_univ _)
  let D : Region x := ⟨U,hx,hu,hs⟩
  have he : IsEvenlyCovered (Total.proj (z := z)) x (Fiber z x) :=
    ⟨inferInstance,U,hx,hu,hu.preimage continuous_proj,D.homeomorph h z,fun _ => rfl⟩
  exact he.to_isEvenlyCovered_preimage

end ZilberPink.PathCover
