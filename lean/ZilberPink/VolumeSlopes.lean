import ZilberPink.VolumeDifference
import ZilberPink.VolumeIntegral

/-!
# Increasing right slopes and decreasing left slopes on dyadic scales
-/

namespace ZilberPink.Transport

open Function Set Filter
open scoped Topology
noncomputable section

namespace Volume

variable {X : Type*} [Lattice X] (V : Volume X)

variable (a b : X)

theorem slopeTail_continuous (n : ℕ) : Continuous (V.slopeTail a b n) :=
  ((V.F_continuous a b).sub ((V.F_continuous a b).comp (continuous_id.add continuous_const))).div_const _

theorem slopeTail_mul (n : ℕ) (x : ℝ) :
    V.slopeTail a b n x * step n = V.F a b x - V.F a b (x+step n) :=
  div_mul_cancel₀ _ (step_pos n).ne'

theorem slopeTail_average (n : ℕ) (s : ℝ) :
    2 * V.slopeTail a b n s = V.slopeTail a b (n+1) s + V.slopeTail a b (n+1) (s+step (n+1)) := by
  apply mul_right_cancel₀ (step_pos (n+1)).ne'
  rw [mul_right_comm,step_half,mul_comm (step n),V.slopeTail_mul,add_mul,
    V.slopeTail_mul,V.slopeTail_mul,add_assoc,← two_mul,step_half]
  ring

theorem slopeTail_forward (s : ℝ) : Monotone (fun n => V.slopeTail a b n s) := by
  apply monotone_nat_of_le_succ
  intro n
  have h := V.slopeTail_anti a b (n+1) (show s ≤ s+step (n+1) from le_add_of_nonneg_right (step_pos _).le)
  linarith only [h,V.slopeTail_average a b n s]

theorem slopeTail_backward (s : ℝ) : Antitone (fun n => V.slopeTail a b n (s-step n)) := by
  apply antitone_nat_of_succ_le
  intro n
  have h := V.slopeTail_average a b n (s-step n)
  rw [show s-step n+step (n+1) = s-step (n+1) by linarith only [step_half n]] at h
  have ht := V.slopeTail_anti a b (n+1)
    (show s-step n ≤ s-step (n+1) by linarith only [step_half n,step_pos (n+1)])
  linarith only [h,ht]

theorem slopeTail_before (s : ℝ) (n m : ℕ) : V.slopeTail a b n s ≤ V.slopeTail a b m (s-step m) :=
  ((V.slopeTail_forward a b s (le_max_left n m)).trans
    (V.slopeTail_anti a b _ (sub_le_self _ (step_pos _).le))).trans
    (V.slopeTail_backward a b s (le_max_right n m))

end Volume

end
end ZilberPink.Transport
