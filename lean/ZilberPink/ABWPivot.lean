import ZilberPink.ABWVectors
import Mathlib.Tactic.Ring

/-!
# Dropping a column with a short integral row

The new columns are obtained by integer elimination.
Their size is bounded by a polynomial. No unimodular
completion of the original list is required.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]

namespace ShortRows

variable {q n : ℕ}

variable (B : Fin (n+1) → ZVec q) (f : ZVec q) (p : Fin (n+1))

def shrink (j : Fin n) : ZVec q :=
  dotProduct f (B p) • B (p.succAbove j) - dotProduct f (B (p.succAbove j)) • B p

theorem size_shrink : size (shrink B f p) ≤ n * (2 * height f * (size B)^2) := by
  have hd (i j) : height (dotProduct f (B i) • B j) ≤ height f * (size B)^2 := by
    rw [height_smul,pow_two,← mul_assoc]
    exact Nat.mul_le_mul ((dot_le _ _).trans (Nat.mul_le_mul_left _ (height_le_size B i))) (height_le_size B j)
  calc
    _ ≤ ∑ _ : Fin n, 2 * height f * (size B)^2 := by
      apply Finset.sum_le_sum
      intro i _
      unfold shrink
      rw [mul_assoc,two_mul]
      exact (height_sub _ _).trans (Nat.add_le_add (hd _ _) (hd _ _))
    _ = _ := by simp

def eliminate : Space q →ₗ[R] Space q :=
  (↑(dotProduct f (B p)) : R) • LinearMap.id - (test f).smulRight (column (B p))

theorem eliminate_eq (x : Space q) :
    eliminate B f p x = (↑(dotProduct f (B p)) : R) • x - test f x • column (B p) := rfl

theorem eliminate_pivot : eliminate B f p (column (B p)) = 0 := by
  rw [eliminate_eq,test_column,sub_self]

theorem eliminate_column (j : Fin n) :
    eliminate B f p (column (B (p.succAbove j))) = column (shrink B f p j) := by
  rw [eliminate_eq,test_column]
  funext i
  simp only [column,shrink,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Int.cast_sub,Int.cast_mul]

theorem eliminate_mem {x : Space q} (hx : x ∈ columns B) :
    eliminate B f p x ∈ columns (shrink B f p) := by
  suffices h : columns B ≤ (columns (shrink B f p)).comap (eliminate B f p) from h hx
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  change eliminate B f p (column (B j)) ∈ columns (shrink B f p)
  rcases p.eq_self_or_eq_succAbove j with rfl | ⟨t,rfl⟩
  · rw [eliminate_pivot]
    exact Submodule.zero_mem _
  rw [eliminate_column]
  exact column_mem _ _

end ShortRows

end
end ZilberPink.DyadicOrbit
