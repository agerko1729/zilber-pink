import ZilberPink.ZCDeriv
import ZilberPink.ZCScale

/-!
# The full differential in a rescaled marking
-/

namespace ZilberPink.Energy.Hermitian.Peripheral

open Matrix
open scoped Matrix.Norms.Elementwise

variable {r : ℕ} {A : Mat r} (P : Peripheral A) (Q : Mat r) {f g : ℂ → ℝ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (hs : f z ≠ 0)
    (u : ℂ) (d : ℝ)

include hf hg hs

theorem piece_scaled (k : ℕ) :
    (d * f z) • pull Q (fderiv ℝ (P.piece f g k) z u) =
      P.term k (g z) (f z)⁻¹ (d * fderiv ℝ f z u) (d * fderiv ℝ g z u)
        (P.B (f z) k * Q) (P.B (f z) (k+1) * Q) := by
  rw [← smul_smul, ← map_smul, P.piece_deriv u k hf hg, map_add, map_smul, map_smul, map_smul,
    P.increment_pull hs, pull_mul, smul_add, smul_smul, smul_smul, term]
  rw [mul_left_comm d]

theorem derivative_scaled :
    (d * f z) • pull Q (fderiv ℝ (fun w => P.model (f w) (g w)) z u) =
      ∑ k ∈ Finset.range P.n, P.term k (g z) (f z)⁻¹ (d * fderiv ℝ f z u) (d * fderiv ℝ g z u)
        (P.B (f z) k * Q) (P.B (f z) (k+1) * Q) := by
  have he : fderiv ℝ (fun w => P.model (f w) (g w)) z u =
      (∑ k ∈ Finset.range P.n, fderiv ℝ (P.piece f g k) z) u :=
    congrArg (fun L : ℂ →L[ℝ] Mat r => L u)
      (fderiv_fun_sum (u := Finset.range P.n) (fun k _ => P.piece_diff k hf hg))
  rw [he, ContinuousLinearMap.sum_apply, map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ => P.piece_scaled Q hf hg hs u d k

end ZilberPink.Energy.Hermitian.Peripheral
