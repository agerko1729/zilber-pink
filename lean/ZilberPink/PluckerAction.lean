import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import ZilberPink.Plucker

/-!
# The tensor action on maximal minors

Index all minors by ordered row tuples, allowing repetitions. Expanding
the determinant by rows gives the usual tensor action directly, with no
choice of order on the row index set and no factorial denominator.
-/

namespace ZilberPink.Plucker

variable {I : Type*}

/-- Tensor power of a matrix, in the product basis. -/
noncomputable def power (k : ℕ) (L : Matrix I I ℂ) :
    Matrix (Fin k → I) (Fin k → I) ℂ :=
  fun s t => ∏ j, L (s j) (t j)

theorem power_integral (k : ℕ) {L : Matrix I I ℂ}
    (hL : ∀ i j, ∃ a : ℤ, (a : ℂ) = L i j) : ∀ s t, ∃ a : ℤ, (a : ℂ) = power k L s t := by
  choose B hB using hL
  intro s t
  exact ⟨∏ j, B (s j) (t j), by simp only [power, Int.cast_prod, hB]⟩

@[simp] theorem power_one [DecidableEq I] (k : ℕ) : power k (1 : Matrix I I ℂ) = 1 := by
  ext s t
  simp only [power, Matrix.one_apply]
  by_cases h : s = t
  · simp [h]
  · rw [if_neg h]
    obtain ⟨j, hj⟩ : ∃ j, s j ≠ t j := by
      by_contra! he
      exact h (funext he)
    exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)

theorem power_mul [Fintype I] (k : ℕ) (L M : Matrix I I ℂ) :
    power k (L * M) = power k L * power k M := by
  ext s t
  simp only [power, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib]

variable {k : ℕ}

private theorem det_rows (A : Matrix (Fin k) (Fin k) ℂ) :
    A.det = ∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, A i (σ i) := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  rfl

/-- Transforming the columns of a matrix transforms the vector of maximal
minors by the tensor power. This holds also for dependent columns. -/
theorem minors_mul_left [Fintype I] (L : Matrix I I ℂ) (A : Matrix I (Fin k) ℂ) :
    minors (L * A) = (power k L).mulVec (minors A) := by
  ext s
  simp only [minors, Matrix.mulVec, dotProduct, power, det_rows, Matrix.submatrix_apply, id_eq,
    Matrix.mul_apply, Fintype.prod_sum, Finset.mul_sum, Finset.prod_mul_distrib]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

/-- If the entries lift along a ring homomorphism, then so do the
minors. In particular this applies to integer and rational entries. -/
theorem minors_lift {R : Type*} [CommRing R] (φ : R →+* ℂ) {A : Matrix I (Fin k) ℂ}
    (hA : ∀ i j, ∃ a, φ a = A i j) : ∀ s, ∃ a, φ a = minors A s := by
  choose B hB using hA
  intro s
  let C : Matrix (Fin k) (Fin k) R := fun i j => B (s i) j
  have he : φ.mapMatrix C = A.submatrix s id := Matrix.ext (fun i j => hB (s i) j)
  exact ⟨C.det, (φ.map_det C).trans (congrArg Matrix.det he)⟩

end ZilberPink.Plucker
