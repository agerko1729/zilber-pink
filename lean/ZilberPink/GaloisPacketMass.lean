import ZilberPink.GaloisPacketField

namespace ZilberPink.GaloisPacket

open RiemannCover IntermediateField Set Function Module
open scoped Topology
noncomputable section

local instance : IsAlgClosure ℚ Kbar := algebraicClosure.isAlgClosure ℚ ℂ
local instance : IsGalois ℚ Kbar := ⟨⟩

variable {E K L : SubfieldQ} (h : K ≤ L) (g : GalQ)

/-- All complex embeddings of the enlarged data field inducing the given embedding of K. -/
def packet : Set (L →+* ℂ) := {σ | σ.comp (IntermediateField.inclusion h).toRingHom = embedding K g}

def mass (S : Set (L →+* ℂ)) : ℝ := S.ncard / (Nat.card (L →+* ℂ) : ℝ)

theorem mem_packet_iff (k : GalQ) : embedding L k ∈ packet h g ↔ g⁻¹ * k ∈ K.fixingSubgroup := by
  change embedding K k = embedding K g ↔ _
  rw [eq_comm,embedding_eq_iff]

theorem packet_restrict (k : E ≤ K) (hg : g ∈ E.fixingSubgroup) :
    packet h g ⊆ packet (k.trans h) 1 := by
  intro σ hσ
  have he : embedding E 1 = embedding E g := (embedding_eq_iff _ _ _).mpr (by simpa only [inv_one,one_mul] using hg)
  change σ.comp _ = embedding E 1
  rw [he]
  exact congrArg (fun τ : K →+* ℂ => τ.comp (IntermediateField.inclusion k).toRingHom) hσ

variable [FiniteDimensional ℚ L]

theorem ncard_packet : (packet h g).ncard = L.fixingSubgroup.relIndex K.fixingSubgroup := by
  let H := L.fixingSubgroup.subgroupOf K.fixingSubgroup
  let f (a : K.fixingSubgroup) : packet h g := ⟨embedding L (g * a.val),(mem_packet_iff _ _ _).mpr (by
    rw [inv_mul_cancel_left];exact a.property)⟩
  have he (a b : K.fixingSubgroup) :
      f a = f b ↔ (a : K.fixingSubgroup ⧸ H) = b := by
    rw [Subtype.ext_iff,QuotientGroup.eq]
    change embedding L (g*a.val) = embedding L (g*b.val) ↔ a.val⁻¹ * b.val ∈ L.fixingSubgroup
    rw [embedding_eq_iff,mul_inv_rev,mul_assoc,inv_mul_cancel_left]
  let q : K.fixingSubgroup ⧸ H → packet h g := fun a => f a.out
  have hi : Injective q := fun a b hh => (Quotient.out_eq a).symm.trans
    (((he a.out b.out).mp hh).trans (Quotient.out_eq b))
  have hs : Surjective q := by
    rintro ⟨σ,hσ⟩
    obtain ⟨k,rfl⟩ := embedding_surjective L σ
    let a : K.fixingSubgroup := ⟨g⁻¹ * k,(mem_packet_iff _ _ _).mp hσ⟩
    refine ⟨a,((he _ a).mpr (Quotient.out_eq _)).trans (Subtype.ext ?_)⟩
    exact congrArg (embedding L) (mul_inv_cancel_left g k)
  exact (Nat.card_congr (Equiv.ofBijective q ⟨hi,hs⟩)).symm

theorem mass_packet [FiniteDimensional ℚ K] : mass (packet h g) = 1 / (finrank ℚ K : ℝ) := by
  have hL : (finrank ℚ L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  have hK : (finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  rw [mass,card_embeddings,div_eq_div_iff hL hK,one_mul,← Nat.cast_mul,ncard_packet,
      K.finrank_eq_fixingSubgroup_index,Subgroup.relIndex_mul_index (fixingSubgroup_le h),
      L.finrank_eq_fixingSubgroup_index]

end
end ZilberPink.GaloisPacket
