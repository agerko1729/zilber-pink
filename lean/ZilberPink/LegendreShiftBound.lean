import ZilberPink.LegendreShiftFraction
import ZilberPink.LegendreShiftNorm
import ZilberPink.CMSeparateInvariant
import ZilberPink.CMParameterIndex
import ZilberPink.LegendreDeltaRational

/-!
# A bound on the difference of shifted exceptional j-values

At the two shared punctures the difference has a simple pole.
At the two remaining poles, separation from the exceptional
parameters -1 and 2 gives a bound polynomial in the discriminant.
-/

namespace ZilberPink.Legendre

noncomputable section

private theorem sum_bound {u v : ℂ} {a b t : ℝ} (hu : ‖u‖^2 ≤ a*t) (hv : ‖v‖^2 ≤ b*t) :
    ‖u+v‖^2 ≤ 2*(a+b)*t :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2).trans
    (by nlinarith only [hu,hv,sq_nonneg (‖u‖-‖v‖)])

private theorem sub_bound {u v : ℂ} {a b t : ℝ} (hu : ‖u‖^2 ≤ a*t) (hv : ‖v‖^2 ≤ b*t) :
    ‖u-v‖^2 ≤ 2*(a+b)*t := by
  rw [sub_eq_add_neg]
  exact sum_bound hu (by rwa [norm_neg])

private theorem pole_bound {u : ℂ} {a m t : ℝ} (hm : 1 ≤ m) (ht : m^4 ≤ t) (h : ‖u‖ ≤ a*m) :
    ‖u^2‖^2 ≤ a^4*t ∧ ‖u‖^2 ≤ a^2*t := by
  have hh (n : ℕ) : ‖u‖^n ≤ a^n*m^n := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg u) h _
  rw [norm_pow,← pow_mul]
  exact ⟨(hh 4).trans (mul_le_mul_of_nonneg_left ht (by positivity)),
    (hh 2).trans (mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hm (by norm_num : 2 ≤ 4)).trans ht) (by positivity))⟩

theorem shifted_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (x y : ℂ), x ∈ exceptional → y ∈ exceptional →
      discIndex x ≤ m → discIndex y ≤ m → y = x-1 →
      ‖jInvariant x-jInvariant y‖^2 ≤ C*((m:ℝ)^4 + ‖jInvariant x‖ + ‖jInvariant y‖) := by
  obtain ⟨A,hA,ha⟩ := inverse_parameter_bound neg_one_exceptional
  obtain ⟨B,hB,hb⟩ := inverse_parameter_bound two_exceptional
  let C := 256^2 * (2 * (2 * (2^2*(2*(4+4)) + 2*(A^4+A^2)) + 2*(B^4+B^2)))
  refine ⟨C,by unfold C; positivity,fun m x y hx hy hmx hmy he => ?_⟩
  have hm : (1:ℝ) ≤ m := Nat.one_le_cast.mpr ((parameterPoints_pos (mem_discIndex hx)).trans_le hmx)
  let t := (m:ℝ)^4 + ‖jInvariant x‖ + ‖jInvariant y‖
  have ht : (m:ℝ)^4 ≤ t := by unfold t; linarith only [norm_nonneg (jInvariant x),norm_nonneg (jInvariant y)]
  have hh : 4 + ‖jInvariant y‖ ≤ 4*t := by
    have hr : (1:ℝ) ≤ (m:ℝ)^4 := one_le_pow₀ hm
    unfold t
    linarith only [hr,norm_nonneg (jInvariant x),norm_nonneg (jInvariant y)]
  have h₁ := sum_bound ((norm_sq_le_jInvariant y).trans hh) ((norm_inv_sq_le_jInvariant hy.1 hy.2.1).trans hh)
  have h₂ : ‖2*(y+y⁻¹)‖^2 ≤ (2^2*(2*(4+4)))*t := by
    rw [norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num,mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left h₁ (by positivity)
  have hu : ‖x⁻¹‖ ≤ A*(m:ℝ) := by
    have h := ha (mem_discIndex hy)
    rw [show y-(-1)=x by rw [he]; ring] at h
    exact h.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hmy) hA.le)
  have hv : ‖(x-2)⁻¹‖ ≤ B*(m:ℝ) :=
    (hb (mem_discIndex hx)).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hmx) hB.le)
  have h₃ := pole_bound hm ht hu
  have h₄ := pole_bound hm ht hv
  have hs := sub_bound (sum_bound h₂ (sub_bound h₃.1 h₃.2)) (sum_bound h₄.1 h₄.2)
  rw [shifted_partial hx.1 hx.2.1 hy.1 hy.2.1 he,norm_mul,show ‖(256:ℂ)‖ = 256 by norm_num,mul_pow]
  unfold C
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hs (by positivity)

end
end ZilberPink.Legendre
