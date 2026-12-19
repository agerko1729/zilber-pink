import ZilberPink.LegendreDeltaInvariant

/-!
# Controlling a Legendre parameter and its inverse by its j-value
-/

namespace ZilberPink.Legendre

noncomputable section

theorem norm_sq_le_jInvariant (x : ℂ) : ‖x‖^2 ≤ 4 + ‖jInvariant x‖ := by
  by_cases hs : ‖x‖ ≤ 2
  · nlinarith only [norm_nonneg (jInvariant x),sq_nonneg (2-‖x‖),hs,norm_nonneg x]
  have hx : 2 < ‖x‖ := lt_of_not_ge hs
  let q := x^2-x
  have hq : ‖x‖^2 ≤ 2*‖q‖ := by
    have h := norm_sub_norm_le (x^2) x
    rw [norm_pow] at h
    change ‖x‖^2-‖x‖ ≤ ‖q‖ at h
    nlinarith only [h,hx]
  have hp : 2 ≤ ‖q‖ := by nlinarith only [hx,hq]
  have he : jInvariant x = 256*(q+1)^3/q^2 := by
    unfold jInvariant q
    congr 1 <;> ring
  have hu : ‖q‖/2 ≤ ‖q+1‖ := by
    have h := norm_sub_norm_le q (-1:ℂ)
    rw [norm_neg,norm_one,sub_neg_eq_add] at h
    linarith
  have hb := pow_le_pow_left₀ (by positivity : 0 ≤ ‖q‖/2) hu 3
  have ht : 32*‖q‖ ≤ ‖jInvariant x‖ := by
    rw [he,norm_div,norm_mul,norm_pow,norm_pow,show ‖(256:ℂ)‖ = 256 by norm_num,
      le_div_iff₀ (show 0 < ‖q‖^2 by positivity)]
    nlinarith only [hb]
  linarith

theorem norm_inv_sq_le_jInvariant {x : ℂ} (h₀ : x ≠ 0) (h₁ : x ≠ 1) :
    ‖x⁻¹‖^2 ≤ 4 + ‖jInvariant x‖ := by
  simpa only [jInvariant_inv h₀ h₁] using norm_sq_le_jInvariant x⁻¹

end
end ZilberPink.Legendre
