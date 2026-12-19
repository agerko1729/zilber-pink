import ZilberPink.GramLeakSpectrum
import ZilberPink.GramLeakEllipsoid

namespace ZilberPink.GramLeak

open Set Function Filter
open scoped Topology
noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {T P : Matrix I J ℂ} {X : Frame J} {Y : Frame I} {L : ℝ}

theorem leak_bound (hL : 0 ≤ L) (hT : ‖relative T X Y‖ ≤ Real.exp L) :
    leak T X Y ≤ Fintype.card I * (L + Real.log 2 / 2) := by
  have hp := positive_bound _ (Real.one_le_exp_iff.mpr hL) hT
  rw [Real.log_exp] at hp
  unfold leak
  linarith only [logVol_le_positive (relative T X Y),hp]

/-- Amplification of the ordinary operator error by the two frames. -/
theorem error_bound {ε : ℝ} (h : ‖T-P‖ ≤ ε) :
    ‖relative T X Y - relative P X Y‖ ≤ ‖(Y⁻¹).val‖ * ‖X.val‖ * ε := by
  unfold relative
  rw [← Matrix.sub_mul,← Matrix.mul_sub]
  calc
    _ ≤ ‖(Y⁻¹).val * (T-P)‖ * ‖X.val‖ := l2_opNorm_mul _ _
    _ ≤ (‖(Y⁻¹).val‖ * ‖T-P‖) * ‖X.val‖ :=
      mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ (‖(Y⁻¹).val‖ * ε) * ‖X.val‖ := by gcongr
    _ = _ := by ring

/-- One direction of the finite-dimensional shift-band estimate. -/
theorem near_isometry {ε : ℝ} (h : ‖T-P‖ ≤ ε) (hi : ‖relative P X Y‖ ≤ 1) :
    positive (relative T X Y) ≤ Fintype.card I * (‖(Y⁻¹).val‖ * ‖X.val‖ * ε) ∧
    leak T X Y ≤ Fintype.card I * (‖(Y⁻¹).val‖ * ‖X.val‖ * ε + Real.log 2 / 2) := by
  let R := ‖(Y⁻¹).val‖ * ‖X.val‖ * ε
  have hr : 0 ≤ R := mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ((norm_nonneg _).trans h)
  have he : ‖relative T X Y‖ ≤ Real.exp R := by
    have hd : ‖relative T X Y - relative P X Y‖ ≤ R := error_bound h
    linarith [norm_sub_norm_le (relative T X Y) (relative P X Y),Real.add_one_le_exp R]
  refine ⟨?_,leak_bound hr he⟩
  simpa only [Real.log_exp] using positive_bound _ (Real.one_le_exp_iff.mpr hr) he

end
end ZilberPink.GramLeak
