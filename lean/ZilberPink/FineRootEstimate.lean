import ZilberPink.ProjectiveHeight

/-!
# Affine height of a root over a common field

The argument uses each absolute value separately.
At a place where the root has modulus at least one,
divide the equation by the penultimate power of the
root before applying the sum estimate.
-/

namespace ZilberPink.ProjectiveHeight

open Height Height.AdmissibleAbsValues Finset Multiset
noncomputable section

variable {K : Type*} [Field K] [AdmissibleAbsValues K]


private theorem mulHeight₁_of_sum {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {z : K} {w c : ι → K}
    (he : z = ∑ i ∈ s, w i)
    (hb : ∀ v : AbsoluteValue K ℝ, 1 ≤ v z → ∀ i ∈ s, v (w i) ≤ v (c i)) :
    mulHeight₁ z ≤ (s.card:ℝ) ^ totalWeight K * ∏ i ∈ s, mulHeight₁ (c i) := by
  have h (v : AbsoluteValue K ℝ) (B : ℝ) (hB : 1 ≤ B)
      (hv : max (v (∑ i ∈ s, w i)) 1 ≤ B * ∏ i ∈ s, max (v (w i)) 1) :
      max (v z) 1 ≤ B * ∏ i ∈ s, max (v (c i)) 1 := by
    by_cases h₀ : 1 ≤ v z
    · rw [he]
      refine hv.trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hB))
      exact Finset.prod_le_prod (fun _ _ => by positivity) (fun i hi => max_le_max_right 1 (hb v h₀ i hi))
    rw [max_eq_right (le_of_not_ge h₀)]
    exact one_le_mul_of_one_le_of_one_le hB (Finset.one_le_prod fun _ _ => le_max_right _ _)
  have hc : (1:ℝ) ≤ s.card := by exact_mod_cast hs.card_pos
  simp only [mulHeight₁_eq,totalWeight]
  rw [Finset.prod_mul_distrib,← Multiset.prod_replicate,← Multiset.map_const,← finprod_prod_comm _ _ (by fun_prop),
    ← Multiset.prod_map_prod,← mul_assoc,← Multiset.prod_map_mul]
  simp only [Function.const_apply]
  gcongr
  · exact finprod_nonneg fun _ => by positivity
  · exact Multiset.prod_map_nonneg fun _ _ => by positivity
  · exact Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => by positivity) fun v _ => h v _ hc (max_abv_sum_one_le v hs w)
  apply finprod_le_finprod (by fun_prop) (fun _ => by positivity) (by fun_prop)
  intro v
  have ht := max_abv_sum_one_le_of_isNonarchimedean (isNonarchimedean _ v.prop) s w
  simpa only [one_mul] using h _ 1 le_rfl (by simpa only [one_mul] using ht)

theorem mulHeight₁_of_recurrence {z : K} {m : ℕ} (hm : 0 < m) (c : ℕ → K)
    (he : z^m = ∑ i ∈ Finset.range m, c i * z^i) :
    mulHeight₁ z ≤ (m:ℝ)^totalWeight K * ∏ i ∈ Finset.range m, mulHeight₁ (c i) := by
  by_cases hz : z = 0
  · rw [hz,mulHeight₁_zero]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast hm)) (Finset.one_le_prod fun _ _ => one_le_mulHeight₁ _)
  let w := fun i => c i * z^i / z^(m-1)
  have hw : z = ∑ i ∈ Finset.range m, w i := by
    simp only [w,div_eq_mul_inv,← Finset.sum_mul,← he]
    rw [← div_eq_mul_inv,eq_div_iff (pow_ne_zero _ hz),← pow_succ',Nat.sub_add_cancel hm]
  have hb (v : AbsoluteValue K ℝ) (hv : 1 ≤ v z) (i : ℕ) (hi : i ∈ Finset.range m) : v (w i) ≤ v (c i) := by
    unfold w
    rw [map_div₀,map_mul,map_pow,map_pow,div_le_iff₀ (pow_pos (zero_lt_one.trans_le hv) _)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hv (Nat.le_sub_one_of_lt (Finset.mem_range.mp hi))) (by positivity)
  simpa only [Finset.card_range] using mulHeight₁_of_sum (Finset.nonempty_range_iff.mpr hm.ne') hw hb

end
end ZilberPink.ProjectiveHeight
