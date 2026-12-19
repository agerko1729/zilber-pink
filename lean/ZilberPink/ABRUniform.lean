import ZilberPink.ABRInverse
import ZilberPink.ABRPower
import ZilberPink.ABRWeil

/-!
# A common comparison constant for all tensor degrees

The exponential base depends on the fixed polarization
and the upper bound for the diagonal. It is independent
of the frame and of the degree. No Hodge type restriction
is imposed on the vector.
-/

namespace ZilberPink.Coordinates.Tensor

open scoped ComplexOrder
noncomputable section

variable {r : ℕ}

def weilLength (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ) (B : Mat r)
    {m k : ℕ} (v : Word r m k → ℂ) := gramLength (rho m k (weilForm w a Q B)) v

theorem weilLength_comparison (Q : Matrix (Fin r) (Fin r) ℚ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ w a (B : Mat r), Polarized w a Q B → ∀ U : ℝ, 1 ≤ U →
      (∀ i, (weilForm w a Q B i i).re ≤ U) →
      ∀ (m k : ℕ) (v : Word r m k → ℂ),
        weilLength w a Q B v ≤ (C*U)^(m*k*5) * ‖v‖ ∧
        ‖v‖ ≤ (C*U)^(m*k*5) * weilLength w a Q B v := by
  let P := ((Q.map (algebraMap ℚ ℂ)).transpose)⁻¹
  let R := 1 + ‖fun i j => P i j‖
  have hR : 1 ≤ R := le_add_of_nonneg_right (norm_nonneg _)
  have hp (i j) : ‖P i j‖ ≤ R := ((norm_le_pi_norm (P i) j).trans
    (norm_le_pi_norm (fun i j => P i j) i)).trans (le_add_of_nonneg_left zero_le_one)
  let C := (r+1:ℝ)^2 * R
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))) hR
  refine ⟨C,hC,fun w a B hB U hU hd m k v => ?_⟩
  let A := weilForm w a Q B
  have hA : A.PosDef := weil_posDef hB
  have h₀ : 0 ≤ U := zero_le_one.trans hU
  rw [pow_mul (C*U) (m*k) 5]
  apply length_comparison _ (rho m k P) (rho_posDef m k hA).posSemidef (one_le_pow₀ hU)
    (rho_diag_bound m k hA hU hd) (pow_le_pow_left₀ h₀ (le_mul_of_one_le_left h₀ hC) _)
  · rw [card_word_pow,← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (sq_nonneg _) hR) h₀
  · intro x
    refine (rho_norm_bound hR hp x).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact pow_le_pow_left₀ (zero_le_one.trans hC) (le_mul_of_one_le_right (zero_le_one.trans hC) hU) _
  intro x
  rw [← rho_mul,show P * A = _ from torusOperator_of_weil hB]
  exact norm_weil_twice hB.basis x

end
end ZilberPink.Coordinates.Tensor
