import ZilberPink.ShortBandCore

/-!
# A bounded quotient of the completed group retaining the prescribed level
-/

namespace ZilberPink.ShortBand

open Function Set Module Trace
noncomputable section
open ProfiniteGrp
variable {Γ : Type} [Group Γ] (B : Subgroup Γ) [B.FiniteIndex] (U : Subgroup B) [U.Normal] [U.FiniteIndex]

theorem exists_quotient :
    ∃ (H : Type) (_ : Group H) (_ : Finite H) (_ : TopologicalSpace H) (_ : DiscreteTopology H)
      (ρ : Completion Γ →* H), Continuous ρ ∧ Nat.card ρ.range ≤ (U.index*B.index)^B.index ∧
      ∀ (a : B) (b : Γ), ρ (eta Γ a.val) = ρ (eta Γ b) → ∃ t ∈ U, a.val * t.val = b := by
  let L := U.map B.subtype
  haveI : L.FiniteIndex := Subgroup.finiteIndex_iff.mpr (by
    rw [show L.index = _ from (Subgroup.index_map_subtype U)]
    exact mul_ne_zero U.index_ne_zero_of_finite B.index_ne_zero_of_finite)
  let H := Γ ⧸ L.normalCore
  letI : TopologicalSpace H := ⊥
  letI : DiscreteTopology H := ⟨rfl⟩
  let f : Γ →* H := QuotientGroup.mk' L.normalCore
  let R := ProfiniteCompletion.lift (P:=ProfiniteGrp.of H) (GrpCat.ofHom f)
  let ρ : Completion Γ →* H := R.hom.toMonoidHom
  have he (a) : ρ (eta Γ a) = f a :=
    congrArg (fun g => g.hom a) (ProfiniteCompletion.lift_eta (P:=ProfiniteGrp.of H) (GrpCat.ofHom f))
  refine ⟨H,inferInstance,inferInstance,inferInstance,inferInstance,ρ,R.hom.continuous_toFun,?_,?_⟩
  · exact (Nat.card_le_card_of_injective (Subtype.val : ρ.range → H) Subtype.val_injective).trans (index_core B U)
  intro a b h
  rw [he,he] at h
  obtain ⟨t,ht,hm⟩ := L.normalCore_le (QuotientGroup.eq.mp h)
  exact ⟨t,ht,mul_eq_of_eq_inv_mul hm⟩

end
end ZilberPink.ShortBand
