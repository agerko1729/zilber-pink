import ZilberPink.Arithmetic
import Mathlib.Data.Matrix.Basis

/-!
# Polynomial tests in fixed matrix coordinates

A polynomial in any linear functions of a matrix has
an expression in the entries with the same differential
along every direction, over an arbitrary field.
-/

namespace ZilberPink.Arithmetic

open MvPolynomial

variable {K : Type*} [Field K] {I : Type*} [Fintype I] {r : ℕ}

noncomputable def diffTest (f : MvPolynomial I K) (z v : I → K) : K :=
  ∑ i, eval z (pderiv i f) * v i

@[simp] theorem diffTest_C (c : K) (z v : I → K) : diffTest (C c) z v = 0 := by
  simp [diffTest]

@[simp] theorem diffTest_X (j : I) (z v : I → K) : diffTest (X j) z v = v j := by
  classical
  unfold diffTest
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    rw [pderiv_X_of_ne hij.symm, map_zero, zero_mul]
  · simp

theorem diffTest_add (f h : MvPolynomial I K) (z v : I → K) :
    diffTest (f + h) z v = diffTest f z v + diffTest h z v := by
  simp only [diffTest, map_add, add_mul, Finset.sum_add_distrib]

theorem diffTest_mul (f h : MvPolynomial I K) (z v : I → K) :
    diffTest (f * h) z v = diffTest f z v * eval z h + eval z f * diffTest h z v := by
  simp only [diffTest, pderiv_mul, map_add, map_mul, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem diffTest_sum {J : Type*} (s : Finset J) (f : J → MvPolynomial I K) (z v : I → K) :
    diffTest (∑ j ∈ s, f j) z v = ∑ j ∈ s, diffTest (f j) z v := by
  simp only [diffTest, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

abbrev Square (K : Type*) (r : ℕ) := Matrix (Fin r) (Fin r) K

def entries (A : Square K r) (i : Fin (r * r)) : K :=
  A (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

def entry (i : Fin (r * r)) : Square K r →ₗ[K] K where
  toFun A := entries A i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Field K] in
@[simp] theorem entries_pair (A : Square K r) (i j : Fin r) :
    entries A (finProdFinEquiv (i, j)) = A i j := by simp [entries]

theorem exists_entry_linear (f : Square K r →ₗ[K] K) :
    ∃ p : MvPolynomial (Fin (r * r)) K,
      (∀ A, eval (entries A) p = f A) ∧ (∀ A B, diffTest p (entries A) (entries B) = f B) := by
  have h (A : Square K r) : (∑ i, ∑ j, A i j * f (Matrix.single i j 1)) = f A := by
    conv_rhs => rw [Matrix.matrix_eq_sum_single A]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show Matrix.single i j (A i j) = A i j • Matrix.single i j (1 : K) by
      rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, smul_eq_mul]
  refine ⟨∑ i, ∑ j, X (finProdFinEquiv (i, j)) * C (f (Matrix.single i j 1)), ?_, ?_⟩
  · intro A
    simp only [map_sum, map_mul, eval_X, eval_C, entries_pair, h]
  intro A B
  simp only [diffTest_sum, diffTest_mul, diffTest_X, diffTest_C, eval_C, entries_pair, mul_zero, add_zero, h]

end ZilberPink.Arithmetic
