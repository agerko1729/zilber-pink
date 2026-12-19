import ZilberPink.LocalPacketProduct

/-!
# Mahler measure on two concentric circles
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket.Cluster

open Polynomial
noncomputable section
open scoped NumberField

open Real

theorem circle_bounds {p : Polynomial ℂ} {a b : ℝ} (ha : 0 < a)
    (h : ∀ z : ℂ, ‖z‖ = 1 → a ≤ ‖p.eval z‖ ∧ ‖p.eval z‖ ≤ b) :
    a ≤ p.mahlerMeasure ∧ p.mahlerMeasure ≤ b := by
  have hp : p ≠ 0 := by
    intro hp
    have h' := (h 1 norm_one).1
    rw [hp,eval_zero,norm_zero] at h'
    exact ha.not_ge h'
  have hb := ha.trans_le ((h 1 norm_one).1.trans (h 1 norm_one).2)
  have he (c : ℝ) (hc : 0 < c) : c = exp (circleAverage (fun _ => log c) 0 1) := by
    simp [circleAverage_def,mul_assoc,exp_log hc]
  have hh (x : ℝ) := h (circleMap 0 1 x) (by simp)
  rw [mahlerMeasure_def_of_ne_zero hp,he a ha,he b hb]
  constructor
  · rw [circleAverage_def,smul_eq_mul]
    gcongr
    exact intervalIntegral.integral_mono_on (by positivity) (by simp) p.intervalIntegrable_mahlerMeasure
      (fun x _ => log_le_log ha (hh x).1)
  · rw [circleAverage_def,smul_eq_mul]
    gcongr
    exact intervalIntegral.integral_mono_on (by positivity) p.intervalIntegrable_mahlerMeasure (by simp)
      (fun x _ => log_le_log (ha.trans_le (hh x).1) (hh x).2)

def scale (t : ℂ) (r : ℝ) : Polynomial ℂ := C (r:ℂ)*X + C t

theorem scale_bound {p : Polynomial ℂ} {t : ℂ} {r a b : ℝ} (hr : 0 < r) (ha : 0 < a)
    (h : ∀ z, ‖z-t‖ = r → a ≤ ‖p.eval z‖ ∧ ‖p.eval z‖ ≤ b) :
    a ≤ (p.comp (scale t r)).mahlerMeasure ∧ (p.comp (scale t r)).mahlerMeasure ≤ b := by
  apply circle_bounds ha
  intro z hz
  rw [eval_comp]
  apply h
  simp [scale,hz,abs_of_pos hr]

private theorem linear_measure (t y : ℂ) {r : ℝ} (hr : 0 < r) :
    ((X-C y).comp (scale t r)).mahlerMeasure = max r ‖y-t‖ := by
  have h : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have he : (X-C y).comp (scale t r) = C (r:ℂ)*(X-C ((y-t)/r)) := by
    rw [sub_comp,X_comp,C_comp,scale,mul_sub,← C_mul,mul_div_cancel₀ _ h,C_sub]
    abel
  rw [he,mahlerMeasure_mul,mahlerMeasure_const,mahlerMeasure_eq_leadingCoeff_mul_prod_roots,
    roots_X_sub_C,leadingCoeff_X_sub_C]
  simp only [norm_one,one_mul,Multiset.map_singleton,Multiset.prod_singleton,norm_div,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hr]
  rw [mul_max_of_nonneg _ _ hr.le,mul_one,mul_div_cancel₀ _ hr.ne']

theorem scale_product (t : ℂ) (s : Finset ℂ) {r : ℝ} (hr : 0 < r) :
    ((∏ y ∈ s, (X-C y)).comp (scale t r)).mahlerMeasure = ∏ y ∈ s, max r ‖y-t‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx,Finset.prod_insert hx,mul_comp,mahlerMeasure_mul,linear_measure _ _ hr,ih]

end
end ZilberPink.Precision.LineApprox.LocalPacket.Cluster
