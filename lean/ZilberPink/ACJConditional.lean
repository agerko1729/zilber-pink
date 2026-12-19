import ZilberPink.ACJEntropy
import ZilberPink.ACJPacking

/-!
# Ambiguity bounds conditional entropy

For uniform labels, the entropy of the second reading
given the first is the mean of its entropy on the cell
through each label. Repeated cells count with their full mass.
-/

namespace ZilberPink.DyadicOrbit.Readings

open Set
noncomputable section

variable {X Y Z : Type} [Fintype X] [DecidableEq Y] [DecidableEq Z] (r : X → Y) (s : X → Z)

def cell (x : X) := Finset.univ.filter fun y => r y = r x

def conditional : ℝ := (∑ x, entropy (cell r x) s) / Fintype.card X

theorem cell_nonempty (x : X) : (cell r x).Nonempty := ⟨x,by simp [cell]⟩

theorem conditional_nonneg : 0 ≤ conditional r s :=
  div_nonneg (Finset.sum_nonneg fun x _ => entropy_nonneg _ _ (cell_nonempty r x)) (Nat.cast_nonneg _)

variable {r s} {k : ℕ}

theorem Ambiguity.card_le (h : Ambiguity r s k) (x : X) : ((cell r x).image s).card ≤ k := by
  rw [← Set.ncard_coe_finset]
  have he : ((cell r x).image s : Set Z) = s '' {y | r y = r x} := by
    ext y
    simp [cell]
  rw [he]
  exact h (r x)

theorem Ambiguity.conditional_le [Nonempty X] (h : Ambiguity r s k) : conditional r s ≤ Real.log k := by
  unfold conditional
  rw [div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  calc
    _ ≤ ∑ _x : X, Real.log (k:ℝ) := Finset.sum_le_sum fun x _ => entropy_bound _ _ (cell_nonempty r x) (h.card_le x)
    _ = _ := by simp [mul_comm]

theorem Ambiguity.conditional_pow [Nonempty X] {B n : ℕ} (h : Ambiguity r s (B^n)) :
    conditional r s ≤ n * Real.log B := by
  simpa only [Nat.cast_pow,Real.log_pow] using h.conditional_le

end

end ZilberPink.DyadicOrbit.Readings
