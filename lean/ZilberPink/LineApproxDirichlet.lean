import ZilberPink.LineApproxLinear

/-!
# An integral auxiliary polynomial of linear cost

The logarithm of its value decreases quadratically
in the parameter. No transcendence hypothesis is
needed to construct the polynomial.
-/

namespace ZilberPink.Precision.LineApprox

open Polynomial
noncomputable section

variable {m : ℕ} {f : Polynomial ℤ}

private theorem cost_bound (hm : 20 ≤ m) (hf : f ≠ 0) (hd : f.natDegree < m)
    (h : ∀ i, ‖(poly f).coeff i‖ ≤ 2*(2:ℝ)^(8*m)) : size f ≤ 11*m := by
  have hd' : (poly f).natDegree < m := by rw [degree_poly]; exact hd
  have he : (poly f).mahlerMeasure ≤ (2:ℝ)^(10*m) := calc
    _ ≤ (poly f).sum (fun _ a => ‖a‖) := mahlerMeasure_le_sum_norm_coeff _
    _ = ∑ i ∈ Finset.range m, ‖(poly f).coeff i‖ := sum_over_range' _ (by simp) m hd'
    _ ≤ ∑ _ ∈ Finset.range m, 2*(2:ℝ)^(8*m) := Finset.sum_le_sum fun i _ => h i
    _ = (m:ℝ) * 2 * (2:ℝ)^(8*m) := by simp [mul_assoc]
    _ ≤ (2:ℝ)^m * 2 * (2:ℝ)^(8*m) := by
      gcongr
      exact_mod_cast Nat.lt_two_pow_self.le
    _ ≤ _ := by rw [← pow_succ,← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h' := Real.log_le_log (mahlerMeasure_pos_of_ne_zero (poly_ne hf)) he
  rw [Real.log_pow,Nat.cast_mul,Nat.cast_ofNat] at h'
  have h₁ : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  have h₂ : (f.natDegree:ℝ) ≤ m := Nat.cast_le.mpr hd.le
  unfold size
  rw [logMahlerMeasure_eq_log_MahlerMeasure]
  nlinarith only [h',h₂,mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) m)]

private theorem card_bounds (hm : 20 ≤ m) :
    m * 2^(8*m) * (2^m)^m ≤ 2^(2*m^2) ∧ (2*2^(2*m^2)*2^(m^2)+1)^2 < (2^(8*m))^m := by
  constructor
  · calc
      _ ≤ 2^m * 2^(8*m) * (2^m)^m := by gcongr; exact Nat.lt_two_pow_self.le
      _ ≤ _ := by
        rw [← pow_mul,← pow_add,← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by nlinarith)
  calc
    _ ≤ (2^(2+2*m^2+m^2))^2 := by
      rw [pow_add,pow_add]
      apply Nat.pow_le_pow_left
      have h : 0 < 2^(2*m^2)*2^(m^2) := by positivity
      norm_num only [Nat.reducePow]
      nlinarith only [h]
    _ < _ := by
      rw [← pow_mul,← pow_mul]
      exact Nat.pow_lt_pow_right (by decide) (by nlinarith)

theorem exists_tiny_value {t : ℂ} (hm : 20 ≤ m) (ht : ‖t‖ ≤ (2:ℝ)^m) :
    ∃ f : Polynomial ℤ, f ≠ 0 ∧ size f ≤ 11*m ∧ ‖(poly f).eval t‖ < Real.exp (-(m:ℝ)^2/4) := by
  obtain ⟨hr,hc⟩ := card_bounds hm
  obtain ⟨f,hf,hd,hh,he⟩ := small_polynomial (t:=t) (by omega) (by exact Nat.one_le_two_pow)
    (by simpa using ht) hr hc
  push_cast at hh he
  refine ⟨f,hf,cost_bound hm hf hd hh,?_⟩
  rcases eq_or_ne ((poly f).eval t) 0 with h|h
  · rw [h,norm_zero]; exact Real.exp_pos _
  apply (Real.log_lt_iff_lt_exp (norm_pos_iff.mpr h)).mp
  have ht := Real.log_lt_log (mul_pos (norm_pos_iff.mpr h) (by positivity)) he
  rw [Real.log_mul (norm_ne_zero_iff.mpr h) (by positivity),Real.log_pow,Nat.cast_pow] at ht
  have hm' : (20:ℝ) ≤ m := by exact_mod_cast hm
  have ha : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  nlinarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num),
    mul_le_mul_of_nonneg_left ha (sq_nonneg (m:ℝ))]

end
end ZilberPink.Precision.LineApprox
