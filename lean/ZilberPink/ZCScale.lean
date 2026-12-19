import ZilberPink.ZCEnd

/-!
# Angular derivative after changing the marking
-/

namespace ZilberPink.Energy.Hermitian.Peripheral

open Matrix
open scoped Matrix.Norms.Elementwise

variable {r : ℕ} {A : Mat r} (P : Peripheral A)

noncomputable def increment (u : ℝ) (T U : Mat r) :=
  Uᴴ * T + Tᴴ * U + u • (Uᴴ * U)

theorem increment_eq {s : ℝ} (hs : s ≠ 0) (T : Mat r) :
    increment s⁻¹ T (s • (P.N * T)) = s • pull T P.step := by
  rw [increment, pull_apply, P.step_eq]
  simp only [conjTranspose_smul, star_trivial, conjTranspose_mul, smul_mul_assoc,
    mul_smul_comm, add_mul, mul_add, smul_add, smul_smul, mul_assoc, inv_mul_cancel_left₀ hs]

theorem increment_pull {s : ℝ} (hs : s ≠ 0) (k : ℕ) (Q : Mat r) :
    s • pull Q (pull (P.B s k) P.step) =
      increment s⁻¹ (P.B s k * Q) (P.B s (k+1) * Q) := by
  rw [pull_mul, B_next, smul_mul_assoc, mul_assoc, P.increment_eq hs]

/-- The derivative in a real direction with components a and b,
multiplied by the radial scale s, after changing the marking. -/
noncomputable def term (k : ℕ) (v u a b : ℝ) (T U : Mat r) : Mat r :=
  (2 * k * a) • pull T (P.angular v) + b • increment u T U

end ZilberPink.Energy.Hermitian.Peripheral
