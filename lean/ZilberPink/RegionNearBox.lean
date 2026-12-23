import ZilberPink.FineGaussian
import ZilberPink.PointSheetCost
import ZilberPink.ReachableTests

/-!
# Confinement of the whole positive region to a prescribed ball
-/

/-!
## Small linear tests for dyadic neighborhoods
-/

namespace ZilberPink.Precision.RegionNear

open Set Function MvPolynomial Metric Coordinates Separation
noncomputable section

variable {n : ℕ}

def axes : Finset ℂ := {1,-1,Complex.I,-Complex.I}

theorem norm_axis {a} (h : a ∈ axes) : ‖a‖ = 1 := by
  simp only [axes,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl <;> simp

theorem height_axis {a} (h : a ∈ axes) : ∃ z : Gaussian.field, (z:ℂ) = a ∧ HeightLE z 0 := by
  obtain ⟨i,hi,_⟩ := Gaussian.clearI
  have he : HeightLE i 0 := (show Clear Gaussian.field 1 0 (i:ℂ) from hi.symm ▸ Gaussian.clearI).height (by decide) (by decide : 1 ≤ 2^0)
  simp only [axes,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨1,rfl,HeightLE.one _⟩
  · exact ⟨-1,rfl,(HeightLE.one _).neg⟩
  · exact ⟨i,hi,he⟩
  exact ⟨-i,congrArg Neg.neg hi,he.neg⟩

theorem axis_test {a} (h : a ∈ axes) (i : Fin n) {v : Gaussian.field} {b : ℕ} (hb : HeightLE v b) :
    C a * X i - C (v:ℂ) ∈ tests (Fin n) (Module.finrank ℚ Gaussian.field + b + 1) := by
  classical
  obtain ⟨z,rfl,hz⟩ := height_axis h
  refine ⟨Gaussian.field,inferInstance,inferInstance,algebraMap Gaussian.field ℂ,C z * X i - C v,by omega,?_,?_,by simp⟩
  · refine (totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans ?_) ?_) <;> simp
  intro e
  have hx : HeightLE ((C z * X i : MvPolynomial _ Gaussian.field).coeff e) 0 := by
    rw [coeff_C_mul,coeff_X']
    split <;> first | rw [mul_one]; exact hz | rw [mul_zero]; exact HeightLE.zero _
  have hc : HeightLE ((C v : MvPolynomial _ Gaussian.field).coeff e) b := by
    rw [coeff_C]
    split <;> first | exact hb | exact HeightLE.zero _
  change HeightLE _ _
  rw [coeff_sub,sub_eq_add_neg]
  exact (hx.add hc.neg).mono (by omega)

end
end ZilberPink.Precision.RegionNear

/-!
## Four real comparisons per complex coordinate
-/

namespace ZilberPink.Precision.RegionNear

open Set Function MvPolynomial Metric Coordinates Separation
noncomputable section

variable {n : ℕ}

def edge (b : ℕ) (a z : ℂ) : ℝ := Gaussian.rounded (b+3) ((a*z).re-2*(2^(b+3):ℝ)⁻¹)

theorem edge_bounds (b : ℕ) (a z : ℂ) :
    (a*z).re-3*(2^(b+3):ℝ)⁻¹ ≤ edge b a z ∧ edge b a z < (a*z).re := by
  have h := Gaussian.rounded_error (b+3) ((a*z).re-2*(2^(b+3):ℝ)⁻¹)
  rw [abs_le,one_div] at h
  have hh : 0 < (2^(b+3):ℝ)⁻¹ := by positivity
  unfold edge
  constructor <;> linarith only [h.1,h.2,hh]

theorem height_edge (b : ℕ) {a z : ℂ} (ha : a ∈ axes) (hz : ‖z‖ ≤ (2:ℝ)^b) :
    ∃ v : Gaussian.field, (v:ℂ) = edge b a z ∧ HeightLE v (3*(b+3)) := by
  have he : |(a*z).re| ≤ 2^b := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rwa [norm_mul,norm_axis ha,one_mul]
  have h₁ : (2^(b+3):ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have h₂ : 0 ≤ (2^(b+3):ℝ)⁻¹ := by positivity
  have hb : 1 ≤ (2:ℝ)^b := one_le_pow₀ (by norm_num)
  have hb' : (2:ℝ)^(b+3) = 2^b*8 := by rw [pow_add]; norm_num
  have hl := Gaussian.rounded_clear (b+3) ((a*z).re-2*(2^(b+3):ℝ)⁻¹) (by
    apply le_sub_iff_add_le.mp
    rw [abs_le] at he ⊢
    constructor <;> linarith only [h₁,h₂,he.1,he.2,hb,hb'])
  have h' := hl
  obtain ⟨v,hv,_⟩ := h'
  refine ⟨v,hv,?_⟩
  have h : Clear Gaussian.field (2^(b+3)) (b+3) (v:ℂ) := hv.symm ▸ hl
  exact (h.height (by positivity) le_rfl).mono (by omega)

def comparison (b : ℕ) (a : ℂ) (z : Vec n) (i : Fin n) : JetRing (n+n) :=
  C a * X (Fin.castAdd n i) - C (edge b a (z i):ℂ)

theorem comparison_eval (b : ℕ) (a : ℂ) (z v : Vec n) (i : Fin n) :
    (eval (RealSampling.pair v) (comparison b a z i)).re = (a*v i).re - edge b a (z i) := by
  simp only [comparison,map_sub,map_mul,eval_X,eval_C,RealSampling.pair,Fin.append_left,Complex.sub_re,Complex.ofReal_re]

def box (b : ℕ) (z : Vec n) : Finset (JetRing (n+n)) :=
  (axes ×ˢ Finset.univ).image (fun p : ℂ × Fin n => comparison b p.1 z p.2)

theorem box_tests (b : ℕ) {z : Vec n} (hz : ‖z‖ ≤ (2:ℝ)^b) :
    ∀ p ∈ box b z, p ∈ tests (Fin (n+n)) (Module.finrank ℚ Gaussian.field + 3*(b+3)+1) := by
  intro p hp
  obtain ⟨⟨a,i⟩,hai,rfl⟩ := Finset.mem_image.mp hp
  have ha := (Finset.mem_product.mp hai).1
  obtain ⟨v,hv,hh⟩ := height_edge b ha ((norm_le_pi_norm z i).trans hz)
  unfold comparison
  rw [← hv]
  exact axis_test ha _ hh

end
end ZilberPink.Precision.RegionNear

/-! ## From coordinate bounds to a ball -/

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
