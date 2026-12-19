import ZilberPink.RiemannArithmeticIndex

/-!
# Polynomial index for the core of a normal subgroup of a fixed subgroup
-/

namespace ZilberPink.ShortBand

open Function Set Module Trace
noncomputable section

variable {Γ : Type} [Group Γ] (B : Subgroup Γ) (U : Subgroup B) [U.Normal]

private def conjugateAt (i : Γ ⧸ B) : Subgroup Γ :=
  (U.map B.subtype).comap (MulAut.conj i.out⁻¹).toMonoidHom

theorem core_eq : (U.map B.subtype).normalCore = ⨅ i : Γ ⧸ B, conjugateAt B U i := by
  apply le_antisymm
  · exact le_iInf fun i g hg => hg i.out⁻¹
  intro g hg a
  let i : Γ ⧸ B := ↑a⁻¹
  have hi : g ∈ conjugateAt B U i := iInf_le (conjugateAt B U) i hg
  obtain ⟨v,hv,he⟩ := hi
  have ha : a * i.out ∈ B := by
    have h : (↑a⁻¹ : Γ ⧸ B) = ↑i.out := (Quotient.out_eq i).symm
    simpa only [inv_inv] using (QuotientGroup.eq.mp h)
  let b : B := ⟨_,ha⟩
  refine ⟨b*v*b⁻¹,Subgroup.Normal.conj_mem (inferInstance : U.Normal) v hv b,?_⟩
  change v.val = i.out⁻¹ * g * i.out⁻¹⁻¹ at he
  change (a * i.out) * v.val * (a * i.out)⁻¹ = a*g*a⁻¹
  rw [he]
  group

theorem index_core [B.FiniteIndex] :
    (U.map B.subtype).normalCore.index ≤ (U.index * B.index)^B.index := by
  letI := Fintype.ofFinite (Γ ⧸ B)
  have h (i : Γ ⧸ B) : (conjugateAt B U i).index = U.index * B.index :=
    ((U.map B.subtype).index_comap_of_surjective (MulAut.conj i.out⁻¹).surjective).trans (Subgroup.index_map_subtype U)
  rw [core_eq]
  refine (Subgroup.index_iInf_le _).trans_eq ?_
  simp only [h,Finset.prod_const,Finset.card_univ,← Nat.card_eq_fintype_card,← B.index_eq_card]

end
end ZilberPink.ShortBand
