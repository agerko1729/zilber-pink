import Mathlib.Algebra.BigOperators.Fin
import ZilberPink.TensorMatrix

/-!
# Linear functionals representing polynomial equations

A polynomial can be evaluated by a linear functional on the matrix
of any sufficiently high tensor power of the augmented representation.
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

theorem linear_eval_of_large_degree (f : MvPolynomial (Fin r × Fin r) ℚ) :
    ∃ n : ℕ, ∀ m ≥ n, ∃ L : Square r m →ₗ[ℂ] ℂ, ∀ T : Mat r,
      L (act m T) = MvPolynomial.eval₂ (algebraMap ℚ ℂ) (fun ij => T ij.1 ij.2) f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, fun m _ => ⟨algebraMap ℚ ℂ a • fixedEntry r m, fun T => ?_⟩⟩
    simp [fixedEntry_act]
  | add p q hp hq =>
    obtain ⟨n, hn⟩ := hp
    obtain ⟨k, hk⟩ := hq
    refine ⟨max n k, fun m hm => ?_⟩
    obtain ⟨L, hL⟩ := hn m ((le_max_left n k).trans hm)
    obtain ⟨K, hK⟩ := hk m ((le_max_right n k).trans hm)
    exact ⟨L + K, fun T => by rw [LinearMap.add_apply, hL, hK, MvPolynomial.eval₂_add]⟩
  | mul_X p ij hp =>
    obtain ⟨n, hn⟩ := hp
    refine ⟨n + 1, ?_⟩
    rintro (_ | m) hm
    · omega
    obtain ⟨L, hL⟩ := hn m (by omega)
    refine ⟨L.comp (slice m ij.1 ij.2), fun T => ?_⟩
    rw [LinearMap.comp_apply, slice_act, map_smul, hL, smul_eq_mul,
      MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, mul_comm]

/-- Each rational polynomial on matrices is a linear form on some
tensor power of the augmented matrix. -/
theorem exists_linear_eval (f : MvPolynomial (Fin r × Fin r) ℚ) :
    ∃ m : ℕ, ∃ L : Square r m →ₗ[ℂ] ℂ, ∀ T : Mat r,
      L (act m T) = MvPolynomial.eval₂ (algebraMap ℚ ℂ) (fun ij => T ij.1 ij.2) f := by
  obtain ⟨n, hn⟩ := linear_eval_of_large_degree f
  exact ⟨n, hn n le_rfl⟩

end ZilberPink.Coordinates.Tensor
