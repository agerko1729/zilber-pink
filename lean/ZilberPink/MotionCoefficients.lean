import ZilberPink.ZVComplex

/-!
# Dilatation from closeness to complex multiplication
-/

namespace ZilberPink.Energy.Motion

open Function Set Filter
open scoped Topology
noncomputable section

open Dilatation Complex

private theorem norm_average {z w : ℂ} {C : ℝ} (hz : ‖z‖ ≤ C) (hw : ‖w‖ ≤ C) :
    ‖(z + I*w)/2‖ ≤ C := by
  rw [norm_div,show ‖(2:ℂ)‖ = 2 by norm_num,div_le_iff₀ (by norm_num)]
  have h := norm_add_le z (I*w)
  rw [norm_mul,norm_I,one_mul] at h
  linarith

theorem anti_bound {L : ℂ →L[ℝ] ℂ} {a : ℂ} {C : ℝ}
    (h : ∀ v, ‖v‖ ≤ 1 → ‖L v - a*v‖ ≤ C) : ‖antiCoeff L‖ ≤ C := by
  have he : L 1 + I*L I = (L 1 - a*1) + I*(L I - a*I) := by
    linear_combination a * I_mul_I
  rw [antiCoeff,he]
  exact norm_average (h 1 (by simp)) (h I (by simp))

theorem linear_bound {L : ℂ →L[ℝ] ℂ} {C : ℝ}
    (h : ∀ v, ‖v‖ ≤ 1 → ‖L v-v‖ ≤ C) : ‖linearCoeff L-1‖ ≤ C := by
  rw [linearCoeff,show (L 1 - I*L I)/2-1 = ((L 1-1)+I*(-(L I-I)))/2 by
    linear_combination - I_mul_I / 2]
  exact norm_average (h 1 (by simp)) (by rw [norm_neg]; exact h I (by simp))

theorem distortion {L : ℂ →L[ℝ] ℂ} {a : ℂ} {C : ℝ}
    (h₁ : ∀ v, ‖v‖ ≤ 1 → ‖L v - v‖ ≤ 1/16)
    (h₂ : ∀ v, ‖v‖ ≤ 1 → ‖L v - a*v‖ ≤ C) :
    ‖L - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1/16 ∧ ‖antiCoeff L‖ ≤ 2*C*‖linearCoeff L‖ := by
  have ha := anti_bound h₂
  have hb := linear_bound h₁
  have hc : 0 ≤ C := (norm_nonneg _).trans ha
  have hd := norm_sub_norm_le (1:ℂ) (linearCoeff L)
  rw [norm_one,norm_sub_rev] at hd
  refine ⟨ContinuousLinearMap.opNorm_le_of_unit_norm (by norm_num) (fun v hv => h₁ v hv.le),ha.trans ?_⟩
  nlinarith only [mul_le_mul_of_nonneg_left (show 1 ≤ 2*‖linearCoeff L‖ by linarith) hc]

end
end ZilberPink.Energy.Motion
