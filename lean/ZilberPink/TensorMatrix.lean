import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import ZilberPink.Hodge

/-!
# Tensor powers of the augmented representation

The extra basis vector, indexed by `none`, is fixed. It lets tensor
powers represent polynomials with terms of different total degrees.
-/

namespace ZilberPink.Coordinates.Tensor

abbrev Slot (r m : ℕ) := Fin m → Option (Fin r)
abbrev Square (r m : ℕ) := Matrix (Slot r m) (Slot r m) ℂ

variable {r : ℕ}

/-- Direct sum of the identity on a line and the given matrix. -/
def pad (T : Mat r) : Matrix (Option (Fin r)) (Option (Fin r)) ℂ
  | none, none => 1
  | some i, some j => T i j
  | _, _ => 0

theorem pad_mul (S T : Mat r) : pad (S * T) = pad S * pad T := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_option]
  cases i <;> cases j <;> simp [pad, Matrix.mul_apply]

@[simp] theorem pad_one : pad (1 : Mat r) = 1 := by
  ext i j
  cases i <;> cases j <;> simp [pad, Matrix.one_apply]

theorem pad_conj (T : Mat r) : pad (T.map (starRingEnd ℂ)) = (pad T).map (starRingEnd ℂ) := by
  ext i j
  cases i <;> cases j <;> simp [pad]

/-- The `m`-fold tensor power in the product basis. -/
noncomputable def act (m : ℕ) (T : Mat r) : Square r m :=
  fun i j => ∏ k, pad T (i k) (j k)

theorem act_mul (m : ℕ) (S T : Mat r) : act m (S * T) = act m S * act m T := by
  ext i j
  simp only [act, pad_mul, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib]

@[simp] theorem act_one (m : ℕ) : act m (1 : Mat r) = 1 := by
  ext i j
  simp only [act, pad_one, Matrix.one_apply]
  by_cases h : i = j
  · simp [h]
  · rw [if_neg h]
    obtain ⟨k, hk⟩ : ∃ k, i k ≠ j k := by
      by_contra! he
      exact h (funext he)
    exact Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk)

theorem act_conj (m : ℕ) (T : Mat r) :
    act m (T.map (starRingEnd ℂ)) = (act m T).map (starRingEnd ℂ) := by
  ext i j
  simp only [act, pad_conj, Matrix.map_apply, map_prod]

end ZilberPink.Coordinates.Tensor
