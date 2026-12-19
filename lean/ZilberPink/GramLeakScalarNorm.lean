import ZilberPink.GramLeakModes
import ZilberPink.GramLeakBound

namespace ZilberPink.GramLeak

open Set Function Filter
open scoped Topology
noncomputable section

open Matrix FrameTaylor CauchyJet
open scoped Matrix.Norms.L2Operator
variable {I : Type} [Fintype I] [DecidableEq I] {d l : ℕ}

/-- A crude norm bound with no factor of the register dimension. -/
theorem scalar_bound {B : Matrix (Fin d) (Fin l) ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ i j, ‖B i j‖ ≤ C) : ‖onModes I B‖ ≤ (2:ℝ)^(d+l)*C := by
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  let w := (onModes I B).mulVec v.ofLp
  have he (i : Fin d) : row w i = ∑ j, B i j • row v.ofLp j := by
    ext x
    change w (i,x) = (EuclideanSpace.proj x : EuclideanSpace ℂ I →L[ℂ] ℂ) _
    rw [map_sum]
    exact onModes_apply _ _ _ _
  have hl : (l:ℝ) ≤ 2^l := by exact_mod_cast (Nat.lt_two_pow_self (n := l)).le
  have hr (i : Fin d) : ‖row w i‖ ≤ (2:ℝ)^l * (C*‖v‖) := by
    rw [he]
    calc
      _ ≤ ∑ j, ‖B i j • row v.ofLp j‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin l, C*‖v‖ := Finset.sum_le_sum fun j _ => by
        rw [norm_smul]
        exact mul_le_mul (hB i j) (row_le v.ofLp j) (norm_nonneg _) hC
      _ = (l:ℝ)*(C*‖v‖) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hl (by positivity)
  change ‖eu w‖ ≤ _
  exact (norm_of_rows w (by positivity) hr).trans_eq (by rw [pow_add];ring)

theorem scalar_leak (X : Frame I) {B : Matrix (Fin d) (Fin l) ℂ} {R : ℝ}
    (hR : 1 ≤ R) (hB : ∀ i j, ‖B i j‖ ≤ R^(d+l)) :
    leak (onModes I B) (copies l X) (copies d X) ≤
      Fintype.card (Modes I d) * ((d+l:ℕ)*Real.log (2*R) + Real.log 2 / 2) := by
  have hb : 1 ≤ 2*R := by linarith
  refine leak_bound (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hb)) ?_
  rw [relative_modes,← Real.log_pow,Real.exp_log (by positivity),mul_pow]
  exact scalar_bound (by positivity) hB

end
end ZilberPink.GramLeak
