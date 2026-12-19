import ZilberPink.GramLeakTail
import ZilberPink.GramLeakComparison

namespace ZilberPink.GramLeak

open Set Function Filter
open scoped Topology
noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator
variable {I : Type} [Fintype I] [DecidableEq I]

def tails (X : Frame I) (b : ℝ) := excess X.val b + excess (X⁻¹).val b

theorem tails_nonneg (X : Frame I) (b : ℝ) : 0 ≤ tails X b := add_nonneg (excess_nonneg ..) (excess_nonneg ..)

theorem tails_bound (X : Frame I) (b : ℝ) : (4*b)*tails X b ≤ moment X.val + moment (X⁻¹).val := by
  rw [tails,mul_add]
  exact add_le_add (excess_le_moment _ _) (excess_le_moment _ _)

def attenuatedVolume (X : Frame I) (b : ℝ) :=
  logVol ((Real.exp (-b):ℂ) • X.val) + logVol ((Real.exp (-b):ℂ) • (X⁻¹).val)

theorem attenuatedVolume_le (X : Frame I) (b : ℝ) :
    attenuatedVolume X b ≤ Fintype.card I * Real.log 2 + tails X b := by
  unfold attenuatedVolume tails
  linarith only [attenuated X.val b,attenuated (X⁻¹).val b]

/-- The displacement depends only on spectral tails outside the
capping interval, even when the condition number is large. -/
theorem perturbation (X : Frame I) {T : Matrix I I ℂ} {b C : ℝ} (hC : 1 ≤ C)
    (hT : ‖T-1‖ ≤ C*Real.exp (-(2*b))) :
    leak T X X ≤ attenuatedVolume X b + Fintype.card I * (Real.log C + (Real.log 3+Real.log 2)/2) := by
  let S := (Real.exp (-b):ℂ) • X.val
  let H := (Real.exp (-b):ℂ) • (X⁻¹).val
  let A := (Real.exp (2*b):ℂ) • (T-1)
  have hc : (Real.exp (-b):ℂ) * Real.exp (2*b) * Real.exp (-b) = 1 := by
    rw [← Complex.ofReal_mul,← Complex.ofReal_mul,← Real.exp_add,← Real.exp_add]
    simp [show -b+2*b+-b = 0 by ring]
  have he : relative T X X = 1 + H*A*S := by
    unfold H A S
    rw [smul_mul_smul,smul_mul_smul,hc,one_smul]
    simp [relative,mul_sub,sub_mul]
  have ha : ‖A‖ ≤ C := by
    unfold A
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    refine (mul_le_mul_of_nonneg_left hT (Real.exp_pos _).le).trans_eq ?_
    rw [mul_left_comm,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
  have h := logVol_shift (H*A*S)
  unfold slack at h
  rw [leak,he,show attenuatedVolume X b = logVol S + logVol H from rfl]
  linarith only [h,logVol_mul (H*A) S,logVol_mul H A,logVol_le_positive A,positive_bound A hC ha]

/-- Ideal movement is bounded using only the error in the inverse. -/
theorem compare_tail {T : Matrix I I ℂ} (hT : T.det = 1) (P X : Frame I) {b C : ℝ}
    (hC : 1 ≤ C) (hP : ‖P.val‖ ≤ 1) (he : ‖T⁻¹-(P⁻¹).val‖ ≤ C*Real.exp (-(2*b))) :
    leak P.val X X ≤ leak T X X + attenuatedVolume X b +
      Fintype.card I * (Real.log C + (Real.log 3+Real.log 2)/2) := by
  have h₁ : ‖T⁻¹*P.val - 1‖ ≤ C*Real.exp (-(2*b)) := by
    rw [← Units.inv_mul P,← sub_mul]
    exact ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hP)).trans he
  have h := leak_mul T (T⁻¹*P.val) X X X
  rw [← mul_assoc,mul_nonsing_inv _ (by simp [hT]),one_mul] at h
  linarith only [h,perturbation X hC h₁]

end
end ZilberPink.GramLeak
