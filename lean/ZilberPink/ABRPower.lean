import ZilberPink.ABRBounds
import ZilberPink.FlagEquationDegree

/-!
# Degree dependence of the tensor operator bound
-/

namespace ZilberPink.Coordinates.Tensor

noncomputable section

variable {r m k : ℕ}

theorem card_word_pow : (Fintype.card (Word r m k) : ℝ) = ((r+1:ℝ)^2)^(m*k) := by
  rw [card_word,pow_mul,pow_two,mul_pow]
  push_cast
  simp only [mul_pow]

private theorem prod_bound {n : ℕ} (f : Fin n → ℂ) {A : ℝ} (h : ∀ i, ‖f i‖ ≤ A) :
    ‖∏ i, f i‖ ≤ A^n := by
  rw [norm_prod]
  exact (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => h i)).trans_eq (by simp)

theorem rho_bound {B : Mat r} {U : ℝ} (hU : 1 ≤ U) (hB : ∀ i j, ‖B i j‖ ≤ U) (s t : Word r m k) :
    ‖rho m k B s t‖ ≤ U^(m*k) := by
  have h₀ : 0 ≤ U := zero_le_one.trans hU
  have hp (i j : Option (Fin r)) : ‖pad B i j‖ ≤ U := by
    cases i <;> cases j <;> simp [pad,hU,h₀,hB]
  have hb (i j : Slot r m) : ‖act m B i j‖ ≤ U^m := prod_bound _ (fun l => hp _ _)
  rw [pow_mul]
  apply prod_bound
  intro i
  unfold Stack.block
  split_ifs
  · exact hb _ _
  rw [norm_zero]
  exact pow_nonneg h₀ _

theorem rho_norm_bound {B : Mat r} {U : ℝ} (hU : 1 ≤ U) (hB : ∀ i j, ‖B i j‖ ≤ U)
    (v : Word r m k → ℂ) : ‖(rho m k B).mulVec v‖ ≤ ((r+1:ℝ)^2*U)^(m*k) * ‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have hb : ‖rho m k B i‖ ≤ U^(m*k) :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr (rho_bound hU hB i)
  rw [mul_pow,← card_word_pow]
  exact (norm_dot_le _ _).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)) (norm_nonneg _))

end
end ZilberPink.Coordinates.Tensor
