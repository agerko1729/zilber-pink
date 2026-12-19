import ZilberPink.ACFCharacters

/-!
# Raising the character test to the last stable depth

If the last stable depth exceeds the original
band length, use its full stable reduction. In
either case the character bound holds relative
to the size of the new modulus.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]

namespace SubspaceDetection

open ShortRows

variable {Γ : Type} [Group Γ] {q : ℕ} (A : Action Γ (Space q)) (F : Frame q) (J : Finset (Fin q))

variable {m l u b : ℕ} {Δ : Submodule R (Space q)}

def raised (D Δ : Submodule R (Space q)) (m l : ℕ) := if l ≤ m then Δ else thick D l

theorem raised_stable (hl : A.Stable (thick (F.space J) l)) (hs : A.Stable Δ)
    (hd : Δ ≤ thick (F.space J) m) :
    A.Stable (raised (F.space J) Δ m l) ∧ raised (F.space J) Δ m l ≤ thick (F.space J) (max m l) := by
  by_cases h : l ≤ m
  · rw [raised,if_pos h,max_eq_left h]
    exact ⟨hs,hd⟩
  rw [raised,if_neg h,max_eq_right (Nat.le_of_lt (lt_of_not_ge h))]
  exact ⟨hl,le_rfl⟩

theorem raised_long (hu : 2 ≤ u) (hm : 2^m ≤ 2*u)
    (hb : ∀ f, F.Character f J Δ m → u < (maxHeight f)^b) (f : ZVec q)
    (hc : F.Character f J (raised (F.space J) Δ m l) (max m l)) :
    2^(max m l) < (maxHeight f)^(b+2) := by
  by_cases h : l ≤ m
  · rw [raised,if_pos h,max_eq_left h] at hc
    rw [max_eq_left h]
    have he := hb f hc
    have hf : 2 ≤ maxHeight f := by
      by_contra! h'
      have ht := Nat.pow_le_pow_left (show maxHeight f ≤ 1 by omega) b
      rw [one_pow] at ht
      omega
    calc
      2^m ≤ 2*u := hm
      _ < 2*(maxHeight f)^b := Nat.mul_lt_mul_of_pos_left he (by decide)
      _ ≤ (maxHeight f)^(b+1) := by rw [pow_succ']; exact Nat.mul_le_mul_right _ hf
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have hl : m ≤ l := by omega
  rw [raised,if_neg h,max_eq_right hl] at hc
  rw [max_eq_right hl]
  have he := full_character_bound hc
  have hh : 2 ≤ 2^l := by simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ l by omega))
  exact he.trans_lt (by
    have hv := Nat.pow_lt_pow_right (by omega : 1 < maxHeight f) (show 1 < b+2 by omega)
    simpa only [pow_one] using hv)

end SubspaceDetection

end
end ZilberPink.DyadicOrbit
