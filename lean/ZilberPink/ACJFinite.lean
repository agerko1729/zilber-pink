import ZilberPink.ACJCount
import ZilberPink.ACJSplit

/-!
# Comparing literal and split readings

After projection of labels to a quotient, injectivity on
the unread box suffices for a comparison. Each reading
permits at most five to the power of the number of
coordinates many values of the other reading.
-/

namespace ZilberPink.DyadicOrbit.Readings

open Set
noncomputable section

variable {ι : Type} (M L : ι → ℕ)

variable {Q : Type} [AddCommGroup Q]

def Matches (π : Labels M →+ Q) (k : ℕ) : Prop :=
  ∃ s : Labels M → Labels M, IsSplit π s ∧
    Ambiguity (literal M L) s k ∧ Ambiguity s (literal M L) k

variable [Fintype ι] [∀ i, NeZero (M i)]

theorem matches_of_injOn {π : Labels M →+ Q} (hπ : Function.Surjective π)
    (hp : ∀ i, 0 < L i) (hd : ∀ i, L i ∣ M i) (hi : InjOn π (box M L))
    {k : ℕ} (hk : 5^Fintype.card ι ≤ k) : Matches M L π k := by
  letI : Finite Q := Finite.of_surjective π hπ
  have hb : (box M L).Nonempty := ⟨0,zero_mem_box M L hp⟩
  obtain ⟨s,hs,hp'⟩ := exists_split hπ hb hi
  have hl := literal_packed M L hp hd
  have hvol := (five_ncard M L fun i => Nat.le_of_dvd (NeZero.pos _) (hd i)).trans
    (Nat.mul_le_mul_right _ hk)
  exact ⟨s,hs,Packed.ambiguity hb hvol hl hp',Packed.ambiguity hb hvol hp' hl⟩

end

end ZilberPink.DyadicOrbit.Readings
