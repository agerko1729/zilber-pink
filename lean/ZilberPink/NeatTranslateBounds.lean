import ZilberPink.NeatTranslateGraph
import ZilberPink.LegendreShiftNorm

/-!
# Growth of the modular invariant at infinity
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

namespace NeatMarker

theorem norm_le {x : ℂ} (hx : x ∈ valid) : ‖x‖ ≤ 24 + 4*‖J x‖ := by
  by_cases hl : ‖x‖ < 1
  · linarith only [hl,norm_nonneg (J x)]
  have hh := le_of_not_gt hl
  have h : x ≠ 0 := fun hz => hx.1 (by simp [hz,lam])
  have hden := denominator_ne hx.1
  have he : x^2 = 4*(lam x)⁻¹ - (2+x⁻¹^2) := by
    unfold lam
    field_simp
    ring
  have h₁ := norm_sub_le (4*(lam x)⁻¹) (2+x⁻¹^2)
  have h₂ := norm_add_le (2 : ℂ) (x⁻¹^2)
  rw [← he,norm_pow,norm_mul,show ‖(4 : ℂ)‖ = 4 by norm_num] at h₁
  rw [norm_pow,show ‖(2 : ℂ)‖ = 2 by norm_num] at h₂
  have hi : ‖x⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hh
  have hk := norm_sq_le_jInvariant (lam x)⁻¹
  rw [jInvariant_inv hx.1 hx.2] at hk
  unfold J
  nlinarith only [h₁,h₂,hk,sq_nonneg (‖(lam x)⁻¹‖-1),
    sq_nonneg (‖x‖-1),mul_self_le_mul_self (norm_nonneg x⁻¹) hi]

end NeatMarker
end
end ZilberPink.Legendre
