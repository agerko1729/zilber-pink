import ZilberPink.ZCEnd

/-!
# The differential of one power in the end model
-/

namespace ZilberPink.Energy.Hermitian.Peripheral

open Matrix
open scoped Matrix.Norms.Elementwise

variable {r : ℕ} {A : Mat r} (P : Peripheral A) {f g : ℂ → ℝ} {z : ℂ} (u : ℂ) (k : ℕ)

private theorem pow_diff (n : ℕ) (hf : DifferentiableAt ℝ f z) :
    f z * fderiv ℝ (fun w => f w ^ n) z u = n * fderiv ℝ f z u * f z ^ n := by
  change f z * fderiv ℝ (f ^ n) z u = _
  rw [fderiv_pow _ hf]
  simp only [nsmul_eq_mul]
  change f z * (n * f z ^ (n - 1) * fderiv ℝ f z u) = _
  cases n with
  | zero => simp
  | succ n => simp only [Nat.add_sub_cancel, pow_succ]; ring

noncomputable def piece (f g : ℂ → ℝ) (k : ℕ) (w : ℂ) :=
  f w ^ (2 * k) • pull (P.N ^ k) (P.angular (g w))

theorem piece_diff (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    DifferentiableAt ℝ (P.piece f g k) z := by
  unfold piece angular
  fun_prop

theorem piece_deriv (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    f z • fderiv ℝ (P.piece f g k) z u =
      (2 * k * fderiv ℝ f z u) • pull (P.B (f z) k) (P.angular (g z)) +
        fderiv ℝ g z u • (f z • pull (P.B (f z) k) P.step) := by
  let a := fun w => f w ^ (2 * k)
  let b := fun w => pull (P.N ^ k) (P.angular (g w))
  have ha : DifferentiableAt ℝ a z := hf.pow _
  have hb : DifferentiableAt ℝ b z := by unfold b angular; fun_prop
  have hd : fderiv ℝ b z u = fderiv ℝ g z u • pull (P.N ^ k) P.step := by
    unfold b angular
    simp only [map_add, map_smul]
    exact congrArg (fun L : ℂ →L[ℝ] Mat r => L u)
      ((hg.hasFDerivAt.smul_const (pull (P.N ^ k) P.step)).const_add (pull (P.N ^ k) P.D)).fderiv
  have he : f z * fderiv ℝ a z u = (2 * k * fderiv ℝ f z u) * a z := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using pow_diff u (2*k) hf
  have hh : fderiv ℝ (P.piece f g k) z u = a z • fderiv ℝ b z u + fderiv ℝ a z u • b z :=
    congrArg (fun L : ℂ →L[ℝ] Mat r => L u) (fderiv_fun_smul ha hb)
  rw [hh, hd, smul_add, smul_smul (f z) (fderiv ℝ a z u), he, P.pull_B, P.pull_B, add_comm]
  simp only [a, b, smul_smul, mul_comm]
  rw [mul_assoc (f z)]

end ZilberPink.Energy.Hermitian.Peripheral
