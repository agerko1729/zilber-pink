import ZilberPink.ACWRaise
import ZilberPink.ACWFlow

/-!
# The Hodge grading on the untwisted filtration and its conjugate
-/

namespace ZilberPink.Coordinates.SplitLimit

open Matrix WeightEstimate Set
open scoped ComplexOrder

noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {B N Y : Mat r}

open HodgeMinors NormedSpace

theorem star_phase (h : N.map (starRingEnd ℂ) = N) (z : ℂ) (v : Vec r) :
    star ((phase N z).mulVec v) = (phase N (star z)).mulVec (star v) := by
  have he : (phase N z).map (starRingEnd ℂ) = phase N (star z) := by
    change (exp (z • N)).conjTranspose.transpose = exp (star z • N)
    rw [← Matrix.exp_conjTranspose,← Matrix.exp_transpose]
    congr 1
    ext i j
    change starRingEnd ℂ (z * N i j) = starRingEnd ℂ z * N i j
    rw [map_mul,show starRingEnd ℂ (N i j) = N i j from congrFun (congrFun h i) j]
  funext i
  rw [← he]
  exact (starRingEnd ℂ).map_mulVec _ _ i

variable (D : Chains N) (h : Relations w a Q B N D.Y)
include h

theorem Relations.twist (b : ℂ) (hb : b^2 = 1) :
    grade w a B * phase N (b*Complex.I) =
      phase N (b*Complex.I) * (upperPart w a B N + b • D.Y) := by
  have h₂ : comm (-Complex.I • D.Y) N = (2:ℂ) • (Complex.I • N) := by
    rw [comm_scale₁,comm,h.bracket]
    module
  have h₃ : comm (Complex.I • N) N = 0 := by rw [comm_scale₁,comm,sub_self,smul_zero]
  rw [phase_comm (h.lower_comm D) h₂ h₃]
  congr 1
  rw [smul_smul,smul_smul,mul_pow,hb,one_mul,Complex.I_sq,mul_assoc,mul_neg,Complex.I_mul_I,neg_neg,mul_one]
  unfold upperPart
  module

end
end ZilberPink.Coordinates.SplitLimit
