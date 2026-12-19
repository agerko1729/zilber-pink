import ZilberPink.GramLeakUniform
import ZilberPink.YHQuadratic

namespace ZilberPink.GramField

open Set Function Filter
open scoped Topology
noncomputable section

open CauchyJet GramLeak Energy.Hermitian Matrix
open scoped Matrix.Norms.L2Operator
variable {n : ℕ} (X Y : Frame (Fin n))

/-- The norm with unit ball given by the frame. -/
def metric (X : Frame (Fin n)) := (X⁻¹).valᴴ * (X⁻¹).val

theorem logNorm_metric (v : Vec n) :
    logNorm (metric X) v = Real.log ‖eu ((X⁻¹).val.mulVec v)‖ := by
  unfold logNorm metric
  rw [show (X⁻¹).valᴴ * (X⁻¹).val = (X⁻¹).valᴴ * 1 * (X⁻¹).val by simp,
    qForm_change,qForm_one,← EuclideanSpace.norm_sq_eq (eu ((X⁻¹).val.mulVec v)),Real.log_pow]
  ring

theorem bound_of_variation {L : ℝ} {T : Mat n}
    (h : ∀ v ≠ 0, logNorm (metric Y) (T.mulVec v) ≤ logNorm (metric X) v + L) :
    ‖relative T X Y‖ ≤ Real.exp L := by
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos L).le fun v => ?_
  change ‖eu ((relative T X Y).mulVec v.ofLp)‖ ≤ _
  let w := X.val.mulVec v.ofLp
  have hv : (X⁻¹).val.mulVec w = v.ofLp := by simp [w,mulVec_mulVec]
  have he : (relative T X Y).mulVec v.ofLp = (Y⁻¹).val.mulVec (T.mulVec w) := by
    simp only [relative,w,mulVec_mulVec,mul_assoc]
  rw [he]
  by_cases hn : eu ((Y⁻¹).val.mulVec (T.mulVec w)) = 0
  · rw [hn,norm_zero]
    positivity
  have hw : w ≠ 0 := fun he => hn (by simp [he,eu])
  have hn' : v ≠ 0 := fun he => hw (by simp [w,he])
  have hh := h w hw
  rw [logNorm_metric,logNorm_metric,hv] at hh
  have ha := Real.exp_le_exp.mpr hh
  change Real.exp (Real.log ‖eu ((Y⁻¹).val.mulVec (T.mulVec w))‖) ≤ Real.exp (Real.log ‖v‖ + L) at ha
  rw [Real.exp_add,Real.exp_log (norm_pos_iff.mpr hn),Real.exp_log (norm_pos_iff.mpr hn')] at ha
  exact ha.trans_eq (mul_comm _ _)

end
end ZilberPink.GramField
