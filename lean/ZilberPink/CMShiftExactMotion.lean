import ZilberPink.CMShiftExactChart

/-!
# Comparing the j-values of opposite small parameters on one period disk
-/

namespace ZilberPink.Legendre.CM

open Complex
open scoped ComplexConjugate
noncomputable section

private theorem sqrt_re_nonneg (u : ℂ) : 0 ≤ (Complex.sqrt u).re := by
  rw [Complex.sqrt,Complex.cpow_inv_two_re]
  exact Real.sqrt_nonneg _

private theorem sqrt_re_lower {u : ℂ} (hu : 0 ≤ u.re) :
    (14/10)*‖Complex.sqrt u‖ ≤ 2*(Complex.sqrt u).re := by
  let s := Complex.sqrt u
  have hs : 0 ≤ s.re := sqrt_re_nonneg u
  have he : s^2 = u := sqrt_sq u
  have ht := congrArg re he
  rw [pow_two,Complex.mul_re] at ht
  change (14/10)*‖s‖ ≤ 2*s.re
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,Complex.sq_norm,normSq_apply]
  linarith only [ht,hu,sq_nonneg s.re]

private theorem sqrt_one_sub {u : ℂ} (h : ‖u‖ ≤ 31/100) :
    ‖1-Complex.sqrt (1-u)‖ ≤ (55/100)*‖u‖ := by
  let w := Complex.sqrt (1-u)
  have hw : w^2 = 1-u := sqrt_sq _
  have he := congrArg re hw
  rw [pow_two,Complex.mul_re,sub_re,one_re] at he
  have h₀ : 83/100 ≤ w.re := by
    nlinarith only [sqrt_re_nonneg (1-u),re_le_norm u,h,he,sq_nonneg w.im]
  have ht : 183/100 ≤ ‖1+w‖ := by
    have hh := re_le_norm (1+w)
    rw [add_re,one_re] at hh
    linarith only [h₀,hh]
  have ha : (1-w)*(1+w)=u := by linear_combination -hw
  have hb := congrArg norm ha
  rw [norm_mul] at hb
  change ‖1-w‖ ≤ (55/100)*‖u‖
  linarith only [hb,mul_le_mul_of_nonneg_left ht (norm_nonneg (1-w)),norm_nonneg u]

private theorem motion {u : ℂ} (h₀ : u ≠ 0) (hu : 0 ≤ u.re) (hn : ‖u‖ ≤ 31/100) :
    ∃ s t : ℂ, 0 < s.re ∧ ‖t‖ ≤ (45/100)*‖u‖ ∧
      cutChart (rightChart s t) = u ∧ cutChart s = T (-u) := by
  let s := Complex.sqrt u
  let w := Complex.sqrt (1-u)
  have hs : s^2 = u := sqrt_sq u
  have hw : w^2 = 1-u := sqrt_sq _
  have hs₀ : 0 < ‖s‖ := norm_pos_iff.mpr (by intro he; simp [he] at hs; exact h₀ hs.symm)
  have hs' : (14/10)*‖s‖ ≤ 2*s.re := sqrt_re_lower hu
  have hs₁ : 0 < s.re := by linarith only [hs',hs₀]
  have hw' : ‖1-w‖ ≤ (55/100)*‖u‖ := sqrt_one_sub hn
  have hw₁ : w ≠ 0 := by
    intro he
    simp only [he,sub_zero,norm_one] at hw'
    linarith only [hw',hn]
  let d := s+w*conj s
  have hd : (1225/1000)*‖s‖ ≤ ‖d‖ := by
    have ha := re_le_norm (s+conj s)
    rw [add_re,conj_re,show s+conj s = d+(1-w)*conj s by unfold d; ring] at ha
    have hb := ha.trans (norm_add_le _ _)
    rw [norm_mul,norm_conj] at hb
    have he : ‖1-w‖ ≤ 175/1000 := by linarith only [hw',hn]
    linarith only [hb,hs',mul_le_mul_of_nonneg_right he hs₀.le]
  have hd' : 0 < ‖d‖ := lt_of_lt_of_le (by positivity) hd
  let t := s*(1-w)/d
  have ht : ‖t‖ ≤ (45/100)*‖u‖ := by
    unfold t
    rw [norm_div,norm_mul,div_le_iff₀ hd']
    linarith only [mul_le_mul_of_nonneg_left hw' hs₀.le,mul_le_mul_of_nonneg_left hd (norm_nonneg u),
      mul_nonneg (norm_nonneg u) hs₀.le]
  have h₁ : 1-t ≠ 0 := by
    intro he
    rw [← sub_eq_zero.mp he,norm_one] at ht
    linarith only [ht,hn]
  refine ⟨s,t,hs₁,ht,?_,?_⟩
  · have he : rightChart s t = s/w := by
      apply (div_eq_div_iff h₁ hw₁).mpr
      have hd₁ : t*d = s*(1-w) := div_mul_cancel₀ _ (norm_pos_iff.mp hd')
      unfold d at hd₁
      linear_combination hd₁
    rw [he,cutChart,div_pow,show 1+s^2/w^2 = 1/w^2 by field_simp; linear_combination hs+hw]
    field_simp
    exact hs
  rw [cutChart,hs,T,show -u-1=-(1+u) by ring,neg_div_neg_eq]

theorem opposite_periods {u : ℂ} (h₀ : u ≠ 0) (hu : 0 ≤ u.re) (hn : ‖u‖ ≤ 31/100) :
    u ∈ cut ∧ T (-u) ∈ cut ∧ ∀ (A : MatZ), 0 < A.det →
      diskDist (frac A (tau u)) (frac A (tau (T (-u)))) ≤ (45/100)*‖u‖ := by
  obtain ⟨s,t,hs,ht,he,hf⟩ := motion h₀ hu hn
  have h : ‖t‖ < 1 := by linarith only [ht,hn]
  refine ⟨he ▸ (cutChart_mem (rightChart_mem hs h).2).2,hf ▸ (cutChart_mem hs).2,fun A hA => ?_⟩
  have hh := cutChart_schwarz hs h hA
  rw [he,hf] at hh
  exact hh.trans ht

end
end ZilberPink.Legendre.CM
