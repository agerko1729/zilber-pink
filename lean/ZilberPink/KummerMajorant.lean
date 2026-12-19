import ZilberPink.KummerBounds
import ZilberPink.KummerTarget

/-!
# Cost of rounding a monic quadratic multiple
-/

namespace ZilberPink.Precision.LineApprox

open Polynomial
noncomputable section

variable {t : ℂ} {A : ℝ} {m : ℕ} (h : Majorant (m+2) t A)
include h

theorem quad_bounds : Bounds A 2 (lifted (quad t)) := by
  have hn : 1+‖t‖ ≤ A := by
    refine le_trans ?_ h.disk
    simpa using pow_le_pow_right₀ (show 1 ≤ 1+‖t‖ by linarith [norm_nonneg t]) (show 1 ≤ m+2 by omega)
  intro i
  rw [lifted,coeff_map]
  change ‖((quad t).coeff i:ℂ)‖ ≤ A^2
  rw [Complex.norm_real,Real.norm_eq_abs]
  rcases le_or_gt i 2 with hi|hi
  · simp only [quad,coeff_add,coeff_X_pow,coeff_C_mul,coeff_X,coeff_C]
    interval_cases i <;> norm_num [abs_mul,abs_pow]
    · nlinarith [norm_nonneg t]
    · nlinarith [Complex.abs_re_le_norm t,h.large]
    · nlinarith [h.large,le_abs_self A]
  rw [coeff_eq_zero_of_natDegree_lt ((quad_degree t).trans_lt hi),abs_zero]
  positivity

omit h in
theorem quad_lift_degree (t : ℂ) : (lifted (quad t)).natDegree ≤ 2 :=
  natDegree_map_le.trans (quad_degree t)

private theorem quad_term :
    (lifted (quad t)*X^m).natDegree ≤ m+2 ∧ Bounds A 4 (lifted (quad t)*X^m) := by
  have hd : (lifted (quad t)*X^m).natDegree ≤ m+2 := by
    refine natDegree_mul_le.trans ?_
    rw [natDegree_X_pow]
    have := quad_lift_degree t
    omega
  refine ⟨hd,Bounds.mul h (quad_bounds h) (j:=1) ?_ hd⟩
  intro i
  rw [coeff_X_pow,pow_one]
  split <;> simp [h.one,h.pos.le]

theorem rounding_bounds {f g : Polynomial ℤ} {a b : Polynomial ℂ}
    (hf : Bounds A 1 (poly f)) (hg : Bounds A 1 (poly g))
    (ha : Bounds A 1 a) (hb : Bounds A 1 b)
    (ha' : a.natDegree + f.natDegree < m+2) (hb' : b.natDegree + g.natDegree < m+2) :
    let p := lifted (quad t)*X^m + (a*poly f + b*poly g)
    p.natDegree ≤ m+2 ∧ Bounds A 5 p ∧ ‖p.eval t‖ ≤ A^3*(‖(poly f).eval t‖ + ‖(poly g).eval t‖) := by
  have hd : (a*poly f).natDegree ≤ m+2 := natDegree_mul_le.trans (by rw [degree_poly]; exact ha'.le)
  have hd' : (b*poly g).natDegree ≤ m+2 := natDegree_mul_le.trans (by rw [degree_poly]; exact hb'.le)
  obtain ⟨hm,ht⟩ := quad_term h
  refine ⟨(natDegree_add_le _ _).trans (max_le hm ((natDegree_add_le _ _).trans (max_le hd hd'))),
    ht.add h ((ha.mul h hf hd).add h (hb.mul h hg hd')),?_⟩
  simp only [eval_add,eval_mul,quad_eval,zero_mul,zero_add]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (ha.eval h (by omega) (by linarith)) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (hb.eval h (by omega) (by linarith)) (norm_nonneg _))

theorem size_bound {q : Polynomial ℤ} (hq : q ≠ 0) (hd : q.natDegree ≤ m+2) (hb : Bounds A 15 (poly q)) :
    size q ≤ (m+2:ℕ) + 16*Real.log A := by
  have hp : (poly q).natDegree < m+2+1 := by rw [degree_poly]; omega
  have he : (poly q).mahlerMeasure ≤ A^16 := calc
    _ ≤ (poly q).sum (fun _ a => ‖a‖) := mahlerMeasure_le_sum_norm_coeff _
    _ = ∑ i ∈ Finset.range (m+2+1), ‖(poly q).coeff i‖ := sum_over_range' _ (by simp) _ hp
    _ ≤ ∑ _ ∈ Finset.range (m+2+1), A^15 := Finset.sum_le_sum fun i _ => hb i
    _ ≤ _ := by
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add_one,pow_succ' A 15]
      exact mul_le_mul_of_nonneg_right h.degree (pow_nonneg h.pos.le _)
  have hl := Real.log_le_log (mahlerMeasure_pos_of_ne_zero (poly_ne hq)) he
  rw [← logMahlerMeasure_eq_log_MahlerMeasure,Real.log_pow] at hl
  exact add_le_add (Nat.cast_le.mpr hd) hl

end
end ZilberPink.Precision.LineApprox
