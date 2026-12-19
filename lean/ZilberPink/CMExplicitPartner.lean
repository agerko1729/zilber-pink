import ZilberPink.CMExplicitDisk
import ZilberPink.CMExplicitProduct

/-!
# The period paired with a value near the cusp by the reciprocal relation
-/

namespace ZilberPink.Legendre.CM

open Delta
noncomputable section

private theorem parameter_value {t : ℂ} (hc : (1+t)/2 ∈ cut) :
    jInvariant ((1+t)/2) - 1728 = 64*t^2*(t^2-9)^2/(1-t^2)^2 := by
  have hn : 1-t^2 ≠ 0 := by
    rw [show 1-t^2=4*((1+t)/2)*(1-(1+t)/2) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (cut_ne_zero hc)) (sub_ne_zero.mpr (cut_ne_one hc).symm)
  rw [jInvariant,show ((1+t)/2)^2*(1-(1+t)/2)^2 = (1-t^2)^2/16 by ring]
  field_simp
  ring

private theorem partner_value {z t : ℂ} (hz : 0 < z.im) (hc : (1+t)/2 ∈ cut)
    (h₁ : h z + 64 ≠ 0) (h₂ : h z - 8 ≠ 0) (ht : t^2 = 9*h z/(h z+64)) :
    (J z + 768 - 1728)*(jInvariant ((1+t)/2)-1728) = 1728^2 := by
  have he : J z + 768 - 1728 = (h z+64)*(h z-8)^2/h z := by
    apply (eq_div_iff (h_ne hz)).mpr
    linear_combination J_mul_h hz
  have ha : t^2-9 = -576/(h z+64) := by rw [ht]; field_simp; ring
  have hb : 1-t^2 = -8*(h z-8)/(h z+64) := by rw [ht]; field_simp; ring
  rw [he,parameter_value hc,ha,hb,ht]
  field_simp [h_ne hz]
  ring

/-- A parameter for the companion j-value whose period is close to i. -/
theorem exists_reciprocal_period {z : ℂ} (hz : 0 < z.im) (hq : ‖nome z‖ ≤ 1/62) :
    ∃ w : ℂ, 0 < w.im ∧ (J z + 768 - 1728)*(J w + 768 - 1728) = 1728^2 ∧
      ‖disk w‖ ≤ (250/19)*‖nome z‖ := by
  have hb := norm_h_bound hz hq
  have he : ‖h z‖ ≤ 112/100 := by
    linarith only [hb,pow_le_pow_left₀ (norm_nonneg _) hq 2]
  have hh : 62 ≤ ‖h z+64‖ := by
    have hd := norm_sub_norm_le (64:ℂ) (-h z)
    rw [sub_neg_eq_add,add_comm,norm_neg,show ‖(64:ℂ)‖ = 64 by norm_num] at hd
    linarith only [hd,he]
  have h₁ : 0 < ‖h z+64‖ := by linarith only [hh]
  have h₂ : h z-8 ≠ 0 := by
    intro hu
    rw [sub_eq_zero.mp hu] at he
    norm_num at he
  let t := Complex.sqrt (9*h z/(h z+64))
  have ht : t^2 = 9*h z/(h z+64) := sqrt_sq _
  have hu : ‖t‖ ≤ 25*‖nome z‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [← norm_pow,ht,norm_div,norm_mul,show ‖(9:ℂ)‖ = 9 by norm_num,div_le_iff₀ h₁]
    linarith only [hb,mul_le_mul_of_nonneg_left hh (sq_nonneg ‖nome z‖),sq_nonneg ‖nome z‖]
  obtain ⟨hc,hd⟩ := disk_tau_bound (show ‖t‖ ≤ 41/100 by linarith only [hu,hq])
  refine ⟨tau ((1+t)/2),tau_upper hc.1 hc.2,?_,by linarith only [hd,hu]⟩
  rw [J_tau hc]
  exact partner_value hz hc (norm_pos_iff.mp h₁) h₂ ht

end
end ZilberPink.Legendre.CM
