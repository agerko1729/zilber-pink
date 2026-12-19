import ZilberPink.RootDepthSum
import ZilberPink.LineApproxResultant
import ZilberPink.LineApproxSize

/-!
# Lower bound on the value of a separable integral polynomial

Outside disks of radius exp(-L) around the roots, the
loss is at most L plus the sum of degree and logarithmic
Mahler measure times the square root of L.
-/

namespace ZilberPink.Precision.LineApprox

open Polynomial
noncomputable section

variable {f : Polynomial ℤ} {s : Finset ℂ}

private theorem integer_resultant (hs : s.val = (poly f).roots) (hf : f ≠ 0) :
    0 ≤ 2 * (s.card:ℝ) * Real.log ‖(poly f).leadingCoeff‖ +
      ∑ x ∈ s, ∑ y ∈ s, Real.log ‖x-y‖ := by
  obtain ⟨hn,h⟩ := resultant_log hs (poly_ne hf)
  rw [← h]
  unfold poly at hn ⊢
  rw [derivative_map,resultant_map_map] at hn ⊢
  exact Real.log_nonneg (int_norm (fun he => hn (by rw [he,map_zero])))

private theorem integer_growth (hs : s.val = (poly f).roots) (hf : f ≠ 0) :
    Real.log ‖(poly f).leadingCoeff‖ + ∑ x ∈ s, growth x = (poly f).logMahlerMeasure := by
  have he : (poly f).mahlerMeasure = ‖(poly f).leadingCoeff‖ * ∏ x ∈ s, max 1 ‖x‖ := by
    rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots,← hs]
    rfl
  have hl := (zero_lt_one.trans_le (one_le_lc hf)).ne'
  have h (x : ℂ) : max 1 ‖x‖ ≠ 0 := (zero_lt_one.trans_le (le_max_left _ _)).ne'
  rw [logMahlerMeasure_eq_log_MahlerMeasure,he,
    Real.log_mul hl (Finset.prod_ne_zero_iff.mpr fun x _ => h x),Real.log_prod (fun x _ => h x)]
  rfl

theorem log_eval_lower {L : ℝ} (hL : 0 ≤ L) (hf : f ≠ 0) (hd : (poly f).Separable) {t : ℂ}
    (ht : ∀ x : ℂ, (poly f).eval x = 0 → Real.exp (-L) ≤ ‖t-x‖) :
    -(L + size f * Real.sqrt L) ≤ Real.log ‖(poly f).eval t‖ := by
  classical
  let s : Finset ℂ := ⟨(poly f).roots,nodup_roots hd⟩
  have hs : s.val = (poly f).roots := rfl
  have he : ∀ x ∈ s, Real.exp (-L) ≤ ‖t-x‖ := fun x hx => ht x ((mem_roots (poly_ne hf)).mp hx)
  have hm := sum_depth s t hL (mahler_nonneg hf) he (integer_growth hs hf).le (integer_resultant hs hf)
  rw [card_eq_degree hs,degree_poly] at hm
  have h : ∀ x ∈ s, ‖t-x‖ ≠ 0 := fun x hx => ((Real.exp_pos _).trans_le (he x hx)).ne'
  rw [eval_prod hs,norm_mul,norm_prod,Real.log_mul (zero_lt_one.trans_le (one_le_lc hf)).ne'
    (Finset.prod_ne_zero_iff.mpr h),Real.log_prod h]
  have hb : ∑ x ∈ s, -Real.log ‖t-x‖ ≤ ∑ x ∈ s, depth t x :=
    Finset.sum_le_sum fun _ _ => le_max_right _ _
  rw [Finset.sum_neg_distrib] at hb
  unfold size
  linarith only [hb,hm,Real.log_nonneg (one_le_lc hf)]

end
end ZilberPink.Precision.LineApprox
