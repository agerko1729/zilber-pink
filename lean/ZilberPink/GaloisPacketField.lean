import ZilberPink.RiemannArithmeticKrull
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

namespace ZilberPink.GaloisPacket

open RiemannCover IntermediateField Set Function Module
open scoped Topology
noncomputable section

local instance : IsAlgClosure ℚ Kbar := algebraicClosure.isAlgClosure ℚ ℂ
local instance : IsGalois ℚ Kbar := ⟨⟩

abbrev SubfieldQ := IntermediateField ℚ Kbar

theorem field_of_open (H : Subgroup GalQ) (hH : IsOpen (H : Set GalQ)) :
    ∃ L : SubfieldQ, FiniteDimensional ℚ L ∧ L.fixingSubgroup = H ∧ finrank ℚ L = H.index := by
  let L := fixedField H
  have he : L.fixingSubgroup = H := InfiniteGalois.fixingSubgroup_fixedField ⟨H,H.isClosed_of_isOpen hH⟩
  refine ⟨L,(InfiniteGalois.isOpen_iff_finite L).mp ?_,he,?_⟩
  · rw [he]; exact hH
  rw [L.finrank_eq_fixingSubgroup_index,he]

variable (L : SubfieldQ)

def embedding (g : GalQ) : L →+* ℂ :=
  (algebraMap Kbar ℂ).comp (g.toRingEquiv.toRingHom.comp L.val.toRingHom)

theorem embedding_eq_iff (g k : GalQ) :
    embedding L g = embedding L k ↔ g⁻¹ * k ∈ L.fixingSubgroup := by
  rw [L.mem_fixingSubgroup_iff]
  constructor
  · intro h x hx
    have he : g x = k x := Subtype.ext (RingHom.congr_fun h ⟨x,hx⟩)
    change g.symm (k x) = x
    rw [← he,g.symm_apply_apply]
  intro h
  apply RingHom.ext
  intro x
  have he : g.symm (k x.val) = x.val := h x.val x.property
  exact congrArg Subtype.val (g.symm_apply_eq.mp he).symm

variable [FiniteDimensional ℚ L]

theorem card_embeddings : Nat.card (L →+* ℂ) = finrank ℚ L := by
  letI : NumberField L := NumberField.of_module_finite ℚ L
  rw [Nat.card_eq_fintype_card,NumberField.Embeddings.card]

theorem embedding_surjective : Surjective (embedding L) := by
  letI : NumberField L := NumberField.of_module_finite ℚ L
  let f : GalQ ⧸ L.fixingSubgroup → (L →+* ℂ) := fun a => embedding L a.out
  have hi : Injective f := fun a b he => (Quotient.out_eq a).symm.trans
    ((QuotientGroup.eq.mpr ((embedding_eq_iff L _ _).mp he)).trans (Quotient.out_eq b))
  have hc : Nat.card (GalQ ⧸ L.fixingSubgroup) = Nat.card (L →+* ℂ) :=
    L.finrank_eq_fixingSubgroup_index.symm.trans (card_embeddings L).symm
  intro g
  obtain ⟨a,ha⟩ := ((Nat.bijective_iff_injective_and_card f).mpr ⟨hi,hc⟩).2 g
  exact ⟨a.out,ha⟩

end
end ZilberPink.GaloisPacket
