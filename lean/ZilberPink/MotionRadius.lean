import ZilberPink.MotionWeights

/-!
# The radius and its reciprocal away from the marked points
-/

namespace ZilberPink.Energy.Motion

open Function Set Filter
open scoped Topology
noncomputable section

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] (p : ι ↪ ℂ)

theorem pow_radius (x : ℂ) : radius p x ^ 2 = radiusSq p x := by
  apply Real.sq_sqrt
  rw [← weight_mul_sq p (Classical.arbitrary ι)]
  exact mul_nonneg (weight_nonneg ..) (sq_nonneg _)

theorem radius_le (i : ι) (x : ℂ) : radius p x ≤ ‖x-p i‖ := by
  have h := mul_le_of_le_one_left (show 0 ≤ sq p i x from sq_nonneg _) (weight_le_one p i x)
  rw [weight_mul_sq,← pow_radius] at h
  unfold sq at h
  nlinarith only [h,norm_nonneg (x-p i)]

theorem radius_pos {x : ℂ} (h : x ∉ range p) : 0 < radius p x := by
  apply Real.sqrt_pos.mpr
  refine div_pos (Finset.prod_pos fun i _ => ?_) (den_pos p x)
  exact pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (fun hh => h ⟨i,hh.symm⟩))) _

theorem weight_center (i j : ι) : weight p i (p j) = if i = j then 1 else 0 := by
  have he (k : ι) (h : k ≠ j) : weight p k (p j) = 0 := by
    have hz := radius_le p j (p j)
    rw [sub_self,norm_zero] at hz
    have hu := weight_mul_sq p k (p j)
    rw [← pow_radius,le_antisymm hz (Real.sqrt_nonneg _),zero_pow two_ne_zero] at hu
    exact (mul_eq_zero.mp hu).resolve_right (pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (p.injective.ne h.symm))))
  split
  · subst i
    rw [← sum_weight p (p j),Finset.sum_eq_single j (fun k _ hk => he k hk) (by simp)]
  · exact he _ (by assumption)

theorem sq_pos (i : ι) {x : ℂ} (h : x ∉ range p) : 0 < sq p i x :=
  pow_pos ((radius_pos p h).trans_le (radius_le p i x)) _

theorem weight_repr (i : ι) {x : ℂ} (h : x ∉ range p) :
    weight p i x = radiusSq p x * (sq p i x)⁻¹ :=
  (eq_div_iff (sq_pos p i h).ne').mpr (weight_mul_sq p i x)

theorem radius_repr {x : ℂ} (h : x ∉ range p) : radiusSq p x = (∑ i, (sq p i x)⁻¹)⁻¹ := by
  have he := sum_weight p x
  simp_rw [weight_repr p _ h] at he
  rw [← Finset.mul_sum] at he
  exact eq_inv_of_mul_eq_one_left he

theorem weight_dist (i : ι) {x : ℂ} (h : x ∉ range p) : weight p i x * ‖x-p i‖ ≤ radius p x := by
  apply le_of_mul_le_mul_right _ (radius_pos p h)
  calc
    _ ≤ weight p i x * ‖x-p i‖ * ‖x-p i‖ :=
      mul_le_mul_of_nonneg_left (radius_le p i x) (mul_nonneg (weight_nonneg ..) (norm_nonneg _))
    _ = _ := by rw [mul_assoc,← pow_two,← sq,weight_mul_sq,← pow_radius,pow_two]

end
end ZilberPink.Energy.Motion
