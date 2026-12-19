import ZilberPink.CauchyGateMatrix
import ZilberPink.CauchyGateProducts
import ZilberPink.CauchyGateBlocks

namespace ZilberPink.CauchyGate

open Set Function Filter
open scoped Topology
noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator
variable {I : Type} [Fintype I] [DecidableEq I] {P Q A B : Matrix I I ℂ} {t M : ℝ}

def cost (M : ℝ) : ℝ := 3*(M-1) + 2*(M*M-1) + (M*M*M-1)

theorem cost_nonneg (hM : 1 ≤ M) : 0 ≤ cost M := by
  have h2 := one_le_mul_of_one_le_of_one_le hM hM
  have h3 := one_le_mul_of_one_le_of_one_le h2 hM
  unfold cost
  linarith

private theorem norm_difference (A B C D P Q : Matrix I I ℂ) :
    ‖fromBlocks A B C D - fromBlocks P 0 0 Q‖ ≤ ‖A-P‖ + ‖B‖ + ‖C‖ + ‖D-Q‖ := by
  simpa only [sub_eq_add_neg,fromBlocks_neg,fromBlocks_add,neg_zero,add_zero] using
    norm_blocks (A-P) B C (D-Q)

/-- Simultaneous control of the doubled operator and its inverse. -/
theorem Approx.doubled (h : Approx t M P A) (k : Approx t M Q B) (hp : P*Q = 1) (hq : Q*P = 1) :
    Approx t (1 + cost M) (fromBlocks P 0 0 Q) (gate A B) ∧
    Approx t (1 + cost M) (fromBlocks Q 0 0 P) (gate A B)⁻¹ := by
  have hu : 1 ≤ 1 + cost M := le_add_of_nonneg_right (cost_nonneg h.one_le)
  have h12 := (h.mul k).error
  rw [hp] at h12
  have h21 := (k.mul h).error
  rw [hq,norm_sub_rev] at h21
  have h3 := ((h.mul k).mul h).error
  rw [hp,one_mul] at h3
  have h11 : ‖A+A-A*B*A-P‖ ≤ 2*((M-1)*t)+(M*M*M-1)*t := by
    rw [show A+A-A*B*A-P = (A-P)+(A-P)-(A*B*A-P) by abel]
    exact (norm_sub_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (by linarith [h.error])) h3)
  constructor
  · refine ⟨h.nonneg,h.le_one,hu,norm_diagonal_le_one h.norm_le k.norm_le,?_⟩
    rw [gate]
    refine (norm_difference _ _ _ _ _ _).trans ?_
    unfold cost
    linarith [k.error]
  · refine ⟨h.nonneg,h.le_one,hu,norm_diagonal_le_one k.norm_le h.norm_le,?_⟩
    rw [inv_gate]
    refine (norm_difference _ _ _ _ _ _).trans ?_
    unfold cost
    linarith [k.error]

end
end ZilberPink.CauchyGate
