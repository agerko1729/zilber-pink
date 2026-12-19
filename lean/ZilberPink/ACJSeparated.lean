import ZilberPink.ACJShort
import ZilberPink.ACJAnnihilator

/-!
# A separated subgroup admits a split reading

The hypothesis concerns literal integral characters in the
adapted frame. It eliminates every small nonzero element
of the annihilator, in any number of copies.
-/

namespace ZilberPink.DyadicOrbit.Readings

open Set
noncomputable section

open ShortRows
local notation "R" => ℤ_[2]
variable {q : ℕ} (F : Frame q) (J : Finset (Fin q)) (Δ : Submodule R (Space q)) (h b : ℕ)

variable {n : ℕ} (L : Index J b → ℕ)

theorem small_eq_singleton (hc : ∀ f, F.Character f J Δ h → n < maxHeight f) (hl : ∀ i, L i ≤ n) :
    (annihilator F J Δ h b : Set (BandLabels J h b)) ∩ small (modulus J h b) L = {0} := by
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨(annihilator F J Δ h b).zero_mem,zero_mem_small _ _⟩)
  rintro y ⟨hy,hs⟩
  change y = 0
  funext p
  obtain ⟨k,j⟩ := p
  choose f hf hb using fun i : J => hs (k,i)
  have hz : f j = 0 := by
    by_contra hn
    have ht := hc _ (character_of_annihilator F J Δ h b hy k f hf ⟨j,hn⟩)
    exact ht.not_ge (extend_bound J fun i => (hb i).trans (hl (k,i)))
  change y (k,j) = 0
  rw [← hf,hz,Int.cast_zero]

def SplitBand : Prop :=
  Matches (modulus J h b) L (QuotientAddGroup.mk' (annihilator F J Δ h b)) (5^(b*q))

theorem splitBand_of_characters
    (hc : ∀ f, F.Character f J Δ h → n < maxHeight f)
    (hp : ∀ i, 0 < L i) (hd : ∀ i, L i ∣ 2^h) (hl : ∀ i, L i ≤ n) :
    SplitBand F J Δ h b L := by
  refine matches_of_small _ L hp hd (small_eq_singleton F J Δ h b L hc hl).subset ?_
  apply Nat.pow_le_pow_right (by decide)
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe]
  exact Nat.mul_le_mul_left _ (by simpa using J.card_le_univ)

end

end ZilberPink.DyadicOrbit.Readings
