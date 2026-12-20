import ZilberPink.RatioLogCompare
import ZilberPink.RatioLogPropagation

/-!
# Error allowances for one propagation step
-/

namespace ZilberPink.RatioLog

open Filter Set CauchyJet
open scoped Topology
noncomputable section

structure Room (m A J V S T : ℕ) : Prop where
  nodes : 0 < S
  order : 0 < T
  radius : 0 < J
  domain : 16*S ≤ 2^m
  jets : 2*T+2 ≤ 2^m
  holes : m + m*(S*T) ≤ J*T
  error : (A+A) + J*(2*T) ≤ V
  saving : (A+A+A)+2 ≤ S*T

namespace Room

variable {m A J V S T : ℕ} (R : Room m A J V S T)
include R

theorem pole : (b J)⁻¹ ≤ 1/2 := by
  have h := b_mono (show 1 ≤ J from R.radius)
  change (2:ℝ)^1 ≤ b J at h
  simpa using inv_anti₀ (by norm_num : (0:ℝ)<2) (by simpa using h : 2 ≤ b J)

theorem paid : (2*(T:ℝ)+2)*(b J)⁻¹^T * (16*S:ℝ)^(S*T) ≤ 1 := by
  have hj : 2*(T:ℝ)+2 ≤ b m := by unfold b; exact_mod_cast R.jets
  have hd : (16:ℝ)*S ≤ b m := by unfold b; exact_mod_cast R.domain
  have hp := mul_le_mul hj (pow_le_pow_left₀ (by positivity) hd (S*T)) (by positivity) (b_pos m).le
  rw [← b_mul,← b_add] at hp
  have hh := hp.trans (b_mono R.holes)
  rw [b_mul] at hh
  rw [inv_pow,mul_right_comm,← div_eq_mul_inv]
  exact (div_le_one (pow_pos (b_pos J) T)).mpr hh

theorem jet_error : b A*b A*(b V)⁻¹ ≤ (b J)⁻¹^(2*T) := by
  have h := b_mono R.error
  rw [b_add,b_add,b_mul] at h
  rw [inv_pow,← div_eq_mul_inv,← one_div]
  exact (div_le_div_iff₀ (b_pos V) (pow_pos (b_pos J) _)).mpr (by simpa only [one_mul] using h)

theorem zero_error : b A*(b A*(b V)⁻¹ + b A*(b A / b (S*T))) < 1 := by
  have h₁ : b A*b A*(b V)⁻¹ ≤ 1/4 := by
    have hg := pow_le_pow_left₀ (inv_nonneg.mpr (b_pos J).le) R.pole (2*T)
    have h₂ : (1/2:ℝ)^(2*T) ≤ (1/2:ℝ)^2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by have := R.order; omega)
    norm_num at h₂
    exact R.jet_error.trans (hg.trans h₂)
  have h₂ : (b A*b A*b A)/b (S*T) ≤ 1/4 := by
    have hg := b_mono R.saving
    rw [b_add,b_add,b_add,show b 2 = 4 by norm_num [b]] at hg
    exact (div_le_div_iff₀ (b_pos _) (by norm_num)).mpr (by simpa only [one_mul] using hg)
  rw [mul_add,← mul_assoc,← mul_div_assoc,← mul_div_assoc,← mul_assoc]
  linarith only [h₁,h₂]

/-- An entire function with small jets at the first S nodes has
small Taylor coefficients of all orders at the next node. -/
theorem next_coefficient {f : ℂ → ℂ} (h : DiskBound f (16*S) (b A))
    (he : ∀ i < S, ∀ r < 2*T, ‖coefficient (shift f i) r‖ ≤ b A*b A*(b V)⁻¹) (r : ℕ) :
    ‖coefficient (shift f S) r‖ ≤ b A/b (S*T) := by
  have hg := extrapolate R.nodes (b_one A) (inv_pos.mpr (b_pos J)) R.pole h
    (fun i hi j hj => (he i hi j hj).trans R.jet_error) R.paid
  have hk := shifted hg (z:=(S:ℂ)) (by norm_num : (0:ℝ) < 1) (by
    rw [Complex.norm_natCast]
    linarith only [show (1:ℝ) ≤ S by exact_mod_cast R.nodes])
  simpa only [one_pow,div_one,b] using hk.coefficient_le r

end Room

end
end ZilberPink.RatioLog
