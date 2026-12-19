import ZilberPink.CMExplicitSmall
import ZilberPink.LegendreReciprocalIdentity

/-!
# Algebraic tests at the three cusps and the two elliptic values
-/

namespace ZilberPink.Legendre

noncomputable section

theorem Delta.h_factors {z u : ℂ} (hz : 0 < z.im) (h₀ : u ≠ 0) (h₁ : u ≠ 1)
    (he : J z+768 = jInvariant u) :
    16*u^2 = h z*(1-u) ∨ 16*(1-u)^2 = h z*u ∨ 16*u⁻¹^2 = h z*(1-u⁻¹) := by
  have hp : (h z*(1-u)-16*u^2)*(h z*u-16*(1-u)^2)*(h z*u*(u-1)-16) = 0 := by
    have hq := J_mul_h hz
    rw [he,jInvariant] at hq
    field_simp [sub_ne_zero.mpr h₁.symm] at hq
    linear_combination hq
  rcases mul_eq_zero.mp hp with ht | ht
  · rcases mul_eq_zero.mp ht with ht | ht
    · exact Or.inl (sub_eq_zero.mp ht).symm
    exact Or.inr (Or.inl (sub_eq_zero.mp ht).symm)
  right
  right
  field_simp
  linear_combination -ht

theorem jInvariant_eq_1728 {x : ℂ} (h₀ : x ≠ 0) (h₁ : x ≠ 1) :
    jInvariant x = 1728 ↔ x = -1 ∨ x = 2 ∨ x = 1/2 := by
  rw [← sub_eq_zero,Reciprocal.j_sub _ h₀ h₁,
    div_eq_iff (mul_ne_zero (pow_ne_zero 2 h₀) (pow_ne_zero 2 (sub_ne_zero.mpr h₁.symm))),zero_mul]
  simp only [mul_eq_zero,sq_eq_zero_iff,show (64:ℂ) ≠ 0 by norm_num,false_or,or_assoc,
    add_eq_zero_iff_eq_neg,sub_eq_zero]
  rw [eq_div_iff two_ne_zero,mul_comm]

private theorem value_ne_one {v : ℂ} (h : ‖v‖ < 1) : v ≠ 1 := by
  intro he
  rw [he,norm_one] at h
  exact h.false

theorem jInvariant_neg_ne {u : ℂ} (h₀ : u ≠ 0) (hu : ‖u‖ ≤ 31/100) :
    jInvariant u ≠ jInvariant (-u) := by
  have hn : ‖u‖ < 1 := by linarith only [hu]
  have hp : u ≠ 1 := value_ne_one hn
  have hm : -u ≠ 1 := value_ne_one (by rwa [norm_neg])
  have ht : ‖u^2‖ + ‖u‖ < 1 := by
    rw [norm_pow]
    linarith only [hu,pow_le_pow_left₀ (norm_nonneg u) hu 2]
  have h₁ : u^2+u-1 ≠ 0 := sub_ne_zero.mpr (value_ne_one ((norm_add_le _ _).trans_lt ht))
  have h₂ : u^2-u-1 ≠ 0 := sub_ne_zero.mpr (value_ne_one ((norm_sub_le _ _).trans_lt ht))
  have h₃ : u^2+1 ≠ 0 := by
    intro h
    rw [add_eq_zero_iff_eq_neg.mp h,norm_neg,norm_one] at ht
    linarith only [ht,norm_nonneg u]
  intro he
  have hb : u*(u^2+u-1)*(u^2-u-1)*(u^2+1) = 0 := by
    unfold jInvariant at he
    field_simp [sub_ne_zero.mpr hp.symm,sub_ne_zero.mpr hm.symm] at he
    rw [eq_div_iff (pow_ne_zero 2 (sub_ne_zero.mpr hm.symm))] at he
    linear_combination -he/2
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero h₀ h₁) h₂) h₃ hb

end
end ZilberPink.Legendre
