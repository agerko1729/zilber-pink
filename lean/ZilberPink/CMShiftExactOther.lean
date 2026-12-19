import ZilberPink.CMShiftExactNome
import ZilberPink.CMShiftExactFactors
import ZilberPink.CMExplicitSeparation
import ZilberPink.CMExplicitDisk
import ZilberPink.LegendreModularOrbits

/-!
# The companion period near i at a nonshared cusp
-/

namespace ZilberPink.Legendre.CM

open Delta
noncomputable section

theorem exclude_other {m n : ℕ} (hm : 7 ≤ m) (hn : n ≤ m)
    {u v : ℂ} (h₀ : u ≠ 0) (h₁ : u ≠ 1) (hu : ‖1-u‖ ≤ 19*‖nome (principal m)‖)
    (hv : v ∈ Points n) (hb : J v+768 = jInvariant (-u)) : False := by
  have hd : ‖1-u‖ ≤ 31/100 := by linarith only [hu,norm_nome_seven hm]
  have h₁' : 1 ≤ ‖1+u‖ := by
    have he := norm_add_le (1-u) (1+u)
    rw [show 1-u+(1+u)=2 by ring,show ‖(2:ℂ)‖ = 2 by norm_num] at he
    linarith only [he,hd]
  have h₀' : 1+u ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le h₁')
  let t := (1-u)/(1+u)
  have ht : ‖t‖ ≤ ‖1-u‖ := by
    rw [show ‖t‖ = ‖1-u‖/‖1+u‖ from norm_div _ _]
    exact div_le_self (norm_nonneg _) h₁'
  obtain ⟨hc,hr⟩ := disk_tau_bound (show ‖t‖ ≤ 41/100 by linarith only [ht,hd])
  let z := tau ((1+t)/2)
  have hz : 0 < z.im := tau_upper hc.1 hc.2
  have hj : J z+768 = jInvariant (-u) := by
    unfold z
    rw [J_tau hc,show (1+t)/2=(1+u)⁻¹ by unfold t; field_simp; ring,
      jInvariant_inv h₀' (by simpa using h₀),show 1+u=S (-u) by unfold S; ring,jInvariant_S]
  have hi : z ≠ Complex.I := by
    intro he
    rw [he,J_I] at hj
    have hnu : -u ≠ 1 := by intro hh; exact h₀' (by linear_combination -hh)
    rcases (jInvariant_eq_1728 (neg_ne_zero.mpr h₀) hnu).mp hj.symm with hu' | hu' | hu'
    · exact h₁ (neg_inj.mp hu')
    · rw [show u = -2 by linear_combination -hu'] at hd
      norm_num at hd
    rw [show u = -(1/2) by linear_combination -hu'] at hd
    norm_num at hd
  have hl := disk_separated (points_of_J_eq hz hv (add_right_cancel (hj.trans hb.symm))) hi hm hn
  change ‖disk z‖ ≤ _ at hr
  linarith only [hl,hr,ht,hu,norm_nonneg (nome (principal m))]

end
end ZilberPink.Legendre.CM
