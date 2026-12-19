import ZilberPink.YDVariation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Scale-invariant disk Poincaré inequality

The Dirichlet integral uses ordinary Euclidean area.
The mean absolute deviation uses normalized disk area.
-/

namespace ZilberPink.Energy.Disk

open Filter MeasureTheory

noncomputable section

variable (D : Disk) {f g : ℂ → ℝ}

theorem radius_mul_average_le (hg : Integrable g D.prob)
    (hg₂ : Integrable (fun z => g z ^ 2) D.prob) :
    D.radius * (∫ x, g x ∂D.prob) ≤ Real.sqrt (∫ x in D.region, g x ^ 2) := by
  let b := ∫ x, g x ∂D.prob
  have hh := integral_mono (hg.const_mul (2*b)) (hg₂.add (integrable_const (b^2))) (fun x =>
    (show 2*b*g x ≤ g x ^ 2 + b^2 by nlinarith [sq_nonneg (g x - b)]))
  change (∫ x, 2*b*g x ∂D.prob) ≤ ∫ x, g x ^ 2 + b^2 ∂D.prob at hh
  rw [integral_const_mul, integral_add hg₂ (integrable_const _), integral_const, probReal_univ, one_smul] at hh
  change 2*b*b ≤ (∫ x, g x ^ 2 ∂D.prob) + b^2 at hh
  have hb : b^2 ≤ (∫ x in D.region, g x ^ 2) / D.area := by
    rw [D.integral_prob, inv_mul_eq_div] at hh
    linarith
  have hr : D.radius^2 ≤ D.area :=
    le_mul_of_one_le_right (sq_nonneg _) (by linarith [Real.two_le_pi])
  have he : (D.radius*b)^2 ≤ ∫ x in D.region, g x ^ 2 := by
    rw [mul_pow, mul_comm]
    exact (mul_le_mul_of_nonneg_left hr (sq_nonneg _)).trans ((le_div_iff₀ D.area_pos).mp hb)
  exact (le_abs_self _).trans (by simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt he)

theorem poincare_of_bound (hf : ∀ z ∈ D.region, DifferentiableAt ℝ f z)
    (hg : ContinuousOn g D.region) (hb : ∀ z ∈ D.region, ‖fderiv ℝ f z‖ ≤ g z) :
    (∫ x, |f x - (∫ y, f y ∂D.prob)| ∂D.prob) ≤ 8 * Real.sqrt (∫ x in D.region, g x ^ 2) := by
  refine (D.mean_variation hf hg hb).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (D.radius_mul_average_le (D.integrable hg) (D.integrable (hg.pow 2))) (by norm_num)

theorem poincare (hf : ∀ z ∈ D.region, ContDiffAt ℝ 1 f z) :
    (∫ x, |f x - (∫ y, f y ∂D.prob)| ∂D.prob) ≤
      8 * Real.sqrt (∫ x in D.region, ‖fderiv ℝ f x‖ ^ 2) :=
  D.poincare_of_bound (fun z hz => (hf z hz).differentiableAt one_ne_zero)
    (fun z hz => ((hf z hz).continuousAt_fderiv one_ne_zero).norm.continuousWithinAt) (fun _ _ => le_rfl)

end
end ZilberPink.Energy.Disk
