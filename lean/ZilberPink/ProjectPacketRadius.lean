import ZilberPink.ClusterData

/-!
# Converting approximation depths between two affine charts
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket.Cluster

open Polynomial
noncomputable section
open scoped NumberField

def turn (t z : ℂ) : ℂ := if ‖t‖ ≤ 1 then z else z⁻¹

@[simp] theorem turn_twice (t z : ℂ) : turn t (turn t z) = z := by
  unfold turn
  split_ifs <;> simp

theorem turn_injective (t : ℂ) : Function.Injective (turn t) := fun _ _ h => by
  simpa using congrArg (turn t) h

theorem turn_small (t : ℂ) : ‖turn t t‖ ≤ 1 := by
  unfold turn
  split_ifs with h
  · exact h
  rw [norm_inv]
  exact inv_le_one_of_one_le₀ (le_of_not_ge h)

theorem exp_smaller {a b c : ℝ} (h : a+c ≤ b) : c*Real.exp a < Real.exp b := calc
  _ < Real.exp c * Real.exp a := mul_lt_mul_of_pos_right (by linarith [Real.add_one_le_exp c]) (Real.exp_pos _)
  _ ≤ _ := by rw [← Real.exp_add,Real.exp_le_exp]; linarith

theorem inverse_near {z t : ℂ} {L : ℝ} (hL : 32 ≤ L) (ht : Real.exp (-(L/4)) ≤ ‖t‖)
    (h : ‖z-t‖ ≤ Real.exp (-(2*L))) : z ≠ 0 ∧ ‖z⁻¹-t⁻¹‖ < Real.exp (-L)/8 := by
  have hz : Real.exp (-(L/4))/2 ≤ ‖z‖ := by
    have h₁ := exp_smaller (show -(2*L)+2 ≤ -(L/4) by linarith)
    have h₂ := norm_sub_norm_le t z
    rw [norm_sub_rev] at h₂
    linarith
  have hz' := norm_pos_iff.mp ((by positivity : 0 < Real.exp (-(L/4))/2).trans_le hz)
  have ht' := norm_pos_iff.mp ((Real.exp_pos _).trans_le ht)
  refine ⟨hz',?_⟩
  rw [show z⁻¹-t⁻¹ = (t-z)/(z*t) by field_simp,norm_div,norm_mul,norm_sub_rev]
  apply (div_lt_iff₀ (mul_pos (norm_pos_iff.mpr hz') (norm_pos_iff.mpr ht'))).mpr
  calc
    _ ≤ Real.exp (-(2*L)) := h
    _ < Real.exp (-(3*L/2))/16 := by
      linarith [exp_smaller (show -(2*L)+16 ≤ -(3*L/2) by linarith)]
    _ = Real.exp (-L)/8 * (Real.exp (-(L/4))/2 * Real.exp (-(L/4))) := by
      rw [show -(3*L/2) = -L+(-(L/4)+(-(L/4))) by ring,Real.exp_add,Real.exp_add]
      ring
    _ ≤ _ := by gcongr

theorem turn_near {z t : ℂ} {L : ℝ} (hL : 32 ≤ L) (ht : Real.exp (-(L/4)) ≤ ‖turn t t‖)
    (h : ‖z-turn t t‖ ≤ Real.exp (-(2*L))) : z ≠ 0 ∧ ‖turn t z-t‖ < Real.exp (-L) := by
  obtain ⟨hz,he⟩ := inverse_near hL ht h
  refine ⟨hz,?_⟩
  by_cases hs : ‖t‖ ≤ 1
  · simp only [turn,if_pos hs] at h ⊢
    exact h.trans_lt (Real.exp_lt_exp.mpr (by linarith))
  simp only [turn,if_neg hs,inv_inv] at he ⊢
  linarith [Real.exp_pos (-L)]

end
end ZilberPink.Precision.LineApprox.LocalPacket.Cluster
