import ZilberPink.RegionNearTests

/-!
# Confinement of the whole positive region to a prescribed ball
-/

namespace ZilberPink.Precision.RegionNear

open Set Function MvPolynomial Metric Coordinates Separation
noncomputable section

variable {n : ℕ}

theorem mem_box (b : ℕ) (z : Vec n) : z ∈ Locus.positive (box b z) := by
  intro p hp
  obtain ⟨⟨a,i⟩,_,rfl⟩ := Finset.mem_image.mp hp
  rw [comparison_eval,sub_pos]
  exact (edge_bounds _ _ _).2

theorem box_subset (b : ℕ) (z : Vec n) : Locus.positive (box b z) ⊆ ball z ((2:ℝ)^b)⁻¹ := by
  intro w hw
  let r := (2^(b+3):ℝ)⁻¹
  have h (i) (a : ℂ) (ha : a ∈ axes) : (a*z i).re - 3*r ≤ (a*w i).re := by
    have hp : comparison b a z i ∈ box b z := Finset.mem_image.mpr ⟨(a,i),Finset.mem_product.mpr ⟨ha,Finset.mem_univ _⟩,rfl⟩
    have he := hw _ hp
    rw [comparison_eval,sub_pos] at he
    exact (edge_bounds _ _ _).1.trans he.le
  have hr : 0 < r := by dsimp [r]; positivity
  have h₀ : 6*r < ((2:ℝ)^b)⁻¹ := by
    have he : 8*r = ((2:ℝ)^b)⁻¹ := by
      dsimp only [r]
      rw [pow_add,mul_inv_rev,← mul_assoc]
      norm_num
    linarith
  rw [mem_ball,dist_eq_norm]
  refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_) h₀
  intro i
  have h₁ := h i 1 (by simp [axes])
  have h₂ := h i (-1) (by simp [axes])
  have h₃ := h i Complex.I (by simp [axes])
  have h₄ := h i (-Complex.I) (by simp [axes])
  simp only [one_mul,neg_mul,Complex.neg_re,Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,zero_sub,neg_neg] at h₁ h₂ h₃ h₄
  have ha : |(w i - z i).re| ≤ 3*r := by rw [abs_le,Complex.sub_re]; constructor <;> linarith
  have hb : |(w i - z i).im| ≤ 3*r := by rw [abs_le,Complex.sub_im]; constructor <;> linarith
  exact (Complex.norm_le_abs_re_add_abs_im _).trans ((add_le_add ha hb).trans_eq (by ring))

theorem exists_region (b : ℕ) (z : Vec n) (hz : ‖z‖ ≤ (2:ℝ)^b) {P : Finset (JetRing (n+n))}
    (hp : z ∈ Locus.positive P) (hP : ∀ f ∈ P, f ∈ tests (Fin (n+n)) b) :
    ∃ Q : Finset (JetRing (n+n)), z ∈ Locus.positive Q ∧ Locus.positive Q ⊆ Locus.positive P ∩ ball z ((2:ℝ)^b)⁻¹ ∧
      ∀ f ∈ Q, f ∈ tests (Fin (n+n)) (Module.finrank ℚ Gaussian.field + 3*(b+3)+1) := by
  classical
  refine ⟨P ∪ box b z,?_,?_,?_⟩
  · exact fun f hf => (Finset.mem_union.mp hf).elim (hp f) (mem_box b z f)
  · exact fun w hw => ⟨fun p hp => hw p (Finset.mem_union_left _ hp),box_subset b z fun p hp => hw p (Finset.mem_union_right _ hp)⟩
  intro f hf
  rcases Finset.mem_union.mp hf with h | h
  · exact tests_mono _ (by omega) (hP f h)
  exact box_tests b hz f h

end
end ZilberPink.Precision.RegionNear
