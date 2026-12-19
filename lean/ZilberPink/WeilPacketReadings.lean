import ZilberPink.WeilPacketField
import ZilberPink.WeilReturnSize

/-!
# Reading the small representative test on number field embeddings
-/

namespace ZilberPink.Trace.ShortWords.TraceField

open Function Set RiemannCover GaloisPacket
noncomputable section

variable {G Γ : Type} [Group G] [Group Γ] {r : ℕ} {ρ : G →* Matrix (Fin r) (Fin r) ℤ}
    {α : Γ →* MulAut (Completion G)} {f : Γ →* GalQ} {m : ℕ} (A : TraceField ρ α f m) (S : Set G) (H : ℕ)

def smallEmbeddings : Set (packet A.le 1) :=
  {σ | ∀ a ∈ Energy.tests S (2*r^2),
    ∃ t : ℤ, |t| ≤ (H:ℤ) ∧ (A.reading σ).val (eta G a) = (t : ZMod (2^m))}

theorem count_small : (A.smallEmbeddings S H).ncard = (smallValues ρ α S m H).ncard := by
  let p := fun σ => (A.reading σ).val
  have hi : Injective p := Subtype.val_injective.comp A.bijective_reading.1
  have he : p '' A.smallEmbeddings S H = smallValues ρ α S m H := by
    apply Subset.antisymm
    · rintro _ ⟨σ,hσ,rfl⟩
      exact ⟨(A.reading σ).property,hσ⟩
    rintro χ ⟨hχ,h⟩
    obtain ⟨σ,hσ⟩ := A.bijective_reading.2 ⟨χ,hχ⟩
    refine ⟨σ,?_,congrArg Subtype.val hσ⟩
    change ∀ a ∈ Energy.tests S (2*r^2),
      ∃ t : ℤ, |t| ≤ (H:ℤ) ∧ (A.reading σ).val (eta G a) = (t : ZMod (2^m))
    rwa [hσ]
  rw [← he,hi.injOn.ncard_image]

end
end ZilberPink.Trace.ShortWords.TraceField
