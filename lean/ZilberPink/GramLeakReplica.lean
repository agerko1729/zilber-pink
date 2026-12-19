import ZilberPink.GramLeakPerturbation
import ZilberPink.GramLeakRegister

namespace ZilberPink.GramLeak

open Set Function Filter
open scoped Topology
noncomputable section

open Matrix
open scoped Kronecker
variable {I : Type} [Fintype I] [DecidableEq I]

private theorem repeat_volume (T : Matrix I I ℂ) (d : ℕ) (u : ℂ) :
    let B := (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ T
    logVol (u • fromBlocks B 0 0 B) = 2*d*logVol (u • T) := by
  dsimp only
  rw [fromBlocks_smul,smul_zero,logVol_blocks,← kronecker_smul,logVol_copies]
  ring

theorem attenuatedVolume_repeat (X : Frame I) (b : ℝ) (d : ℕ) :
    attenuatedVolume (double (copies d X)) b = 2*d*attenuatedVolume X b := by
  unfold attenuatedVolume
  rw [mul_add]
  exact congrArg₂ (· + ·) (repeat_volume X.val d (Real.exp (-b)))
    (repeat_volume (X⁻¹).val d (Real.exp (-b)))

/-- The capping height is half the exponential accuracy exponent. -/
def cap (d : ℕ) : ℝ := (d:ℝ)*Real.log 2/2

theorem cap_nonneg (d : ℕ) : 0 ≤ cap d := by unfold cap;positivity

theorem decay_cap (d : ℕ) : (1/2:ℝ)^d = Real.exp (-(2*cap d)) := by
  rw [cap,show 2*((d:ℝ)*Real.log 2/2) = d*Real.log 2 by ring,
    Real.exp_neg,← Real.log_pow,Real.exp_log (by positivity),one_div,inv_pow]

end
end ZilberPink.GramLeak
