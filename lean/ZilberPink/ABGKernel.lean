import ZilberPink.ABGBand
import ZilberPink.ABGIndex

/-!
# Controlling the index by the annihilator on one band

If the common kernel on the original lattice modulo
2^m is killed by 2^j with j less than m, that same
power clears the entire enlargement. The corresponding
index bound is independent of m.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]
variable {E Γ : Type} [AddCommGroup E] [Module R E] [Group Γ]

namespace Action

variable (A : Action Γ E)

/-- Every vector in the common kernel on the original
band is killed there by the specified power of two. -/
def Killed (m j : ℕ) : Prop :=
  ∀ x : E, (∀ g, PadicInt.toZModPow m (A.e (A.ρ g x)) = 0) → (2 : R)^j • x ∈ multiples E m

private theorem shrink {m j t : ℕ} (h : A.Killed m j) (hc : multiples A.Enlargement t ≤ A.embedding.range) :
    multiples A.Enlargement (max t m - m + j) ≤ A.embedding.range := by
  rintro _ ⟨v,rfl⟩
  have ha : (2 : R)^(max t m) • v ∈ multiples A.Enlargement (max t m) := ⟨v,rfl⟩
  obtain ⟨x,hx⟩ := hc (multiples_antitone (le_max_left _ _) ha)
  have hz (g) : PadicInt.toZModPow m (A.e (A.ρ g x)) = 0 := by
    rw [← A.test_embedding,hx,← map_zero (A.test m g)]
    apply A.test_congr
    rw [sub_zero]
    exact multiples_antitone (le_max_right _ _) ha
  obtain ⟨y,hy⟩ := h x hz
  change (2 : R)^m • y = (2 : R)^j • x at hy
  refine ⟨y,?_⟩
  change A.embedding y = (2 : R)^(max t m - m + j) • v
  have he : (2 : R)^m • A.embedding y = (2 : R)^m • ((2 : R)^(max t m - m + j) • v) := by
    rw [← map_smul,hy,map_smul,hx,smul_smul,smul_smul,← pow_add,← pow_add,
      show j + max t m = m + (max t m - m + j) by omega]
  ext l
  exact mul_left_cancel₀ (pow_ne_zero m (show (2 : R) ≠ 0 from two_ne_zero)) (DFunLike.congr_fun he l)

variable [Module.Free R E] [Module.Finite R E]

theorem clearing_of_killed (hs : A.Separates) {m j : ℕ} (hj : j < m) (h : A.Killed m j) :
    multiples A.Enlargement j ≤ A.embedding.range := by
  classical
  obtain ⟨t,_,_,_,ht,_⟩ := A.exists_index hs
  have he : ∃ t, multiples A.Enlargement t ≤ A.embedding.range := ⟨t,ht⟩
  have hc := Nat.find_spec he
  have hl := Nat.find_min' he (A.shrink h hc)
  have hle : Nat.find he ≤ j := by omega
  exact (multiples_antitone hle).trans hc

theorem index_le_of_killed (hs : A.Separates) {m j : ℕ} (hj : j < m) (h : A.Killed m j) :
    A.embedding.range.toAddSubgroup.index ≤ 2^(j * finrank R E) := by
  obtain ⟨S⟩ := A.exists_translates hs
  have hl : (multiples A.Enlargement j).toAddSubgroup ≤ A.embedding.range.toAddSubgroup :=
    A.clearing_of_killed hs hj h
  have hi := AddSubgroup.relIndex_mul_index hl
  rw [multiples_index S.basis.dualBasis.equivFun,Fintype.card_fin] at hi
  exact Nat.le_of_dvd (pow_pos (by decide) _) (dvd_of_mul_left_eq _ hi)

end Action

end
end ZilberPink.DyadicOrbit
