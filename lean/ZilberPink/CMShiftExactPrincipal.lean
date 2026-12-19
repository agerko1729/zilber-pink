import ZilberPink.CMShiftExactShared
import ZilberPink.CMShiftExactOther
import ZilberPink.CMParameterIndex

/-!
# The three principal cusp cases for the shifted pair
-/

namespace ZilberPink.Legendre

open CM Delta
noncomputable section

theorem CM.opposite_principal_false {m n : ℕ} (hm : 7 ≤ m) (hn : n ≤ m) (hp : principal m ∈ Points m)
    {u v : ℂ} (h₀ : u ≠ 0) (h₁ : u ≠ 1) (h₂ : -u ≠ 1) (hv : v ∈ Points n)
    (ha : J (principal m)+768 = jInvariant u) (hb : J v+768 = jInvariant (-u)) : False := by
  have hz := points_upper hp
  have hq := norm_nome_seven hm
  rcases h_factors hz h₀ h₁ ha with ht | ht | ht
  · exact exclude_shared hm hn hp h₀ (norm_parameter_small hz hq ht) hv ha hb
  · have ht' : 16*(1-u)^2 = h (principal m)*(1-(1-u)) := by rw [sub_sub_cancel]; exact ht
    exact exclude_other hm hn h₀ h₁ (norm_parameter_small hz hq ht') hv hb
  have ha' : J (principal m)+768 = jInvariant u⁻¹ := by rw [jInvariant_inv h₀ h₁,ha]
  have hb' : J v+768 = jInvariant (-u⁻¹) := by rw [← inv_neg,jInvariant_inv (neg_ne_zero.mpr h₀) h₂,hb]
  exact exclude_shared hm hn hp (inv_ne_zero h₀) (norm_parameter_small hz hq ht) hv ha' hb'

theorem small_jInvariant {x : ℂ} (hx : x ∈ exceptional) (hm : discIndex x < 7) :
    jInvariant x = 0 ∨ jInvariant x = 1728 := by
  obtain ⟨σ,he⟩ := conjugate_dominant hx
  rw [← map_jInvariant] at he
  rcases index_small (primitivePoints_subset _ (mem_discIndex hx).2) hm with h | h
  · rw [h,J_principal_three] at he
    exact Or.inl (σ.injective (he.trans (map_zero σ).symm))
  rw [h,principal_four,J_I] at he
  exact Or.inr (σ.injective (he.trans (map_ofNat σ 1728).symm))

private theorem small_opposite {u : ℂ} (h₀ : u ≠ 0) (h₁ : u ≠ 1) (h₂ : -u ≠ 1)
    (h : jInvariant u = 0 ∨ jInvariant u = 1728) (h' : jInvariant (-u) = 0 ∨ jInvariant (-u) = 1728) :
    False := by
  rw [jInvariant_eq_zero h₀ h₁,jInvariant_eq_1728 h₀ h₁] at h
  rw [jInvariant_eq_zero (neg_ne_zero.mpr h₀) h₂,jInvariant_eq_1728 (neg_ne_zero.mpr h₀) h₂] at h'
  rcases h with hu | rfl | rfl | rfl
  · rcases h' with hv | hv | hv | hv
    · exact h₀ (by linear_combination (hv-hu)/2)
    all_goals rw [neg_eq_iff_eq_neg.mp hv] at hu; norm_num at hu
  all_goals norm_num at h'

theorem opposite_of_max_false {u : ℂ} (hu : u ∈ exceptional) (hv : -u ∈ exceptional)
    (hs : ∀ σ : ℂ ≃+* ℂ, discIndex (σ (-u)) ≤ discIndex u) : False := by
  by_cases hm : 7 ≤ discIndex u
  · obtain ⟨σ,he⟩ := conjugate_dominant hu
    have hu' := exceptional_stable hu σ
    have hv' := exceptional_stable hv σ
    have ht := hs σ
    rw [map_neg] at hv' ht
    have hp := principal_mem_primitivePoints (primitivePoints_subset _ (mem_discIndex hu).2)
    exact opposite_principal_false hm ht (primitivePoints_subset _ hp) hu'.1 hu'.2.1 hv'.2.1
      (primitivePoints_subset _ (mem_discIndex hv').2) he.symm (J_patch _ (Patch.covers hv'.1 hv'.2.1))
  have hv' : discIndex (-u) ≤ discIndex u := hs (RingEquiv.refl _)
  exact small_opposite hu.1 hu.2.1 hv.2.1 (small_jInvariant hu (by omega)) (small_jInvariant hv (by omega))

end
end ZilberPink.Legendre
