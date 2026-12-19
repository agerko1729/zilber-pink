import ZilberPink.GaloisPacketMass
import Mathlib.Data.Set.Card

/-!
# Passage from an enlarged data field

Each embedding of the reduced trace field admits the same
number of extensions. A lower frequency bound for a subset
of the enlarged packet therefore descends under restriction.
-/

namespace ZilberPink.GaloisPacket

open Set RiemannCover IntermediateField
noncomputable section

variable {E K L : SubfieldQ} [FiniteDimensional ℚ K] [FiniteDimensional ℚ L]
    (h : E ≤ K) (k : K ≤ L) (T : Set (packet h 1)) (U : Set (L →+* ℂ))

theorem frequency_of_restrictions (c : ℕ)
    (hv : ∀ σ ∈ U, ∃ τ ∈ T, σ.comp (IntermediateField.inclusion k).toRingHom = τ.val)
    (hu : (packet (h.trans k) 1).ncard ≤ c*U.ncard) :
    (packet h 1).ncard ≤ c*T.ncard := by
  classical
  letI : NumberField K := NumberField.of_module_finite ℚ K
  letI : NumberField L := NumberField.of_module_finite ℚ L
  letI := Fintype.ofFinite T
  let N := L.fixingSubgroup.relIndex K.fixingSubgroup
  have hn : 0 < N := by
    rw [show N = (packet k 1).ncard from (ncard_packet k 1).symm]
    exact (ncard_pos (toFinite _)).mpr ⟨embedding L 1,rfl⟩
  let g := fun τ : T => (embedding_surjective K τ.val.val).choose
  have hg (τ : T) : embedding K (g τ) = τ.val.val := (embedding_surjective K _).choose_spec
  have hi : U ⊆ ⋃ τ : T, packet k (g τ) := by
    intro σ hσ
    obtain ⟨τ,hτ,he⟩ := hv σ hσ
    exact mem_iUnion.mpr ⟨⟨τ,hτ⟩,he.trans (hg ⟨τ,hτ⟩).symm⟩
  have hm : U.ncard ≤ T.ncard*N := calc
    _ ≤ (⋃ τ : T, packet k (g τ)).ncard := ncard_le_ncard hi (toFinite _)
    _ ≤ ∑ τ : T, (packet k (g τ)).ncard := ncard_iUnion_le_of_fintype _
    _ = _ := by simp only [ncard_packet,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      ← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,Nat.cast_id]; rfl
  have he : (packet (h.trans k) 1).ncard = (packet h 1).ncard*N := by
    rw [ncard_packet,ncard_packet,mul_comm]
    exact (Subgroup.relIndex_mul_relIndex _ _ _ (fixingSubgroup_le k) (fixingSubgroup_le h)).symm
  rw [he] at hu
  exact Nat.le_of_mul_le_mul_right (hu.trans ((Nat.mul_le_mul_left c hm).trans_eq (mul_assoc _ _ _).symm)) hn

end
end ZilberPink.GaloisPacket
