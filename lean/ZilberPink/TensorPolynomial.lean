import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import ZilberPink.TensorMatrix

/-!
# Linear functionals representing polynomial equations

A polynomial can be evaluated by a linear functional on the matrix
of any tensor power of the augmented representation whose exponent
is at least the total degree.
Multiplication by a variable fixes the first row and column indices
of the next tensor power. Addition uses a common tensor degree.
-/

namespace ZilberPink.Coordinates.Tensor

variable {r : ℕ}

/-- Selecting only the fixed line in each factor gives the constant one. -/
private def fixedEntry (r m : ℕ) : Square r m →ₗ[ℂ] ℂ where
  toFun A := A (fun _ => none) (fun _ => none)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem fixedEntry_act (m : ℕ) (T : Mat r) : fixedEntry r m (act m T) = 1 := by
  simp [fixedEntry, act, pad]

/-- The block with first row index `i` and first column index `j`. -/
private def slice (m : ℕ) (i j : Fin r) : Square r (m + 1) →ₗ[ℂ] Square r m where
  toFun A u v := A (Fin.cons (some i) u) (Fin.cons (some j) v)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem slice_act (m : ℕ) (i j : Fin r) (T : Mat r) :
    slice m i j (act (m + 1) T) = T i j • act m T := by
  ext u v
  change act (m + 1) T (Fin.cons (some i) u) (Fin.cons (some j) v) = T i j * act m T u v
  simp [act, Fin.prod_univ_succ, pad]

/-- Evaluation is a linear form in degree equal to the total degree
of the polynomial, and in every higher padded tensor degree. -/
theorem linear_eval_of_degree (f : MvPolynomial (Fin r × Fin r) ℚ) :
    ∀ m ≥ f.totalDegree, ∃ L : Square r m →ₗ[ℂ] ℂ, ∀ T : Mat r,
      L (act m T) = MvPolynomial.eval₂ (algebraMap ℚ ℂ) (fun ij => T ij.1 ij.2) f := by
  classical
  open MvPolynomial in
  induction f using MvPolynomial.induction_on'' with
  | C a =>
    refine fun m _ => ⟨algebraMap ℚ ℂ a • fixedEntry r m, fun T => ?_⟩
    simp [fixedEntry_act]
  | monomial_add x c f hx hc hf hmon =>
    intro m hm
    have hz : coeff x f = 0 := not_ne_iff.mp (mt mem_support_iff.mpr hx)
    have hmx : (monomial x c).totalDegree ≤ (monomial x c + f).totalDegree := by
      apply Finset.sup_mono
      simp [support_monomial, mem_support_iff, hz, hc]
    have hmf : f.totalDegree ≤ (monomial x c + f).totalDegree := by
      apply Finset.sup_mono
      intro y hy
      have hxy : x ≠ y := fun h => hx (h ▸ hy)
      simpa [mem_support_iff, coeff_monomial, hxy] using hy
    obtain ⟨L, hL⟩ := hmon m (hmx.trans hm)
    obtain ⟨K, hK⟩ := hf m (hmf.trans hm)
    exact ⟨L + K, fun T => by rw [LinearMap.add_apply, hL, hK, eval₂_add]⟩
  | mul_X p ij hp =>
    by_cases hz : p = 0
    · exact fun m _ => ⟨0, fun _ => by simp [hz]⟩
    rw [totalDegree_mul_of_isDomain hz (X_ne_zero ij), totalDegree_X]
    rintro (_ | m) hm
    · omega
    obtain ⟨L, hL⟩ := hp m (by omega)
    refine ⟨L.comp (slice m ij.1 ij.2), fun T => ?_⟩
    rw [LinearMap.comp_apply, slice_act, map_smul, hL, smul_eq_mul, eval₂_mul, eval₂_X, mul_comm]

theorem linear_eval_of_large_degree (f : MvPolynomial (Fin r × Fin r) ℚ) :
    ∃ n : ℕ, ∀ m ≥ n, ∃ L : Square r m →ₗ[ℂ] ℂ, ∀ T : Mat r,
      L (act m T) = MvPolynomial.eval₂ (algebraMap ℚ ℂ) (fun ij => T ij.1 ij.2) f :=
  ⟨f.totalDegree, linear_eval_of_degree f⟩

/-- Each rational polynomial on matrices is a linear form on some
tensor power of the augmented matrix. -/
theorem exists_linear_eval (f : MvPolynomial (Fin r × Fin r) ℚ) :
    ∃ m : ℕ, ∃ L : Square r m →ₗ[ℂ] ℂ, ∀ T : Mat r,
      L (act m T) = MvPolynomial.eval₂ (algebraMap ℚ ℂ) (fun ij => T ij.1 ij.2) f := by
  obtain ⟨n, hn⟩ := linear_eval_of_large_degree f
  exact ⟨n, hn n le_rfl⟩

end ZilberPink.Coordinates.Tensor
