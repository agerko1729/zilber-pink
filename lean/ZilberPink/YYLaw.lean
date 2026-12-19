import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Oriented tests of a relative law

We work directly with arbitrary probability measures on the real line
having finite second moment. No common probability space is needed.
-/

namespace ZilberPink.Transport
open MeasureTheory
noncomputable section

structure Law where
  μ : Measure ℝ
  prob : IsProbabilityMeasure μ
  sq_integrable : Integrable (fun x : ℝ => x ^ 2) μ

attribute [instance] Law.prob

namespace Law
variable (P : Law)

/-- Reversal changes the sign of the relative variable. -/
def test (rev : Bool) (z : ℝ) : ℝ := ∫ x, max ((if rev then -x else x) - z) 0 ∂P.μ

def second : ℝ := ∫ x, x ^ 2 ∂P.μ

def quadraticTail (L : ℝ) : ℝ := ∫ x, if L < |x| then x ^ 2 else 0 ∂P.μ

theorem tail_integrable (L : ℝ) :
    Integrable (fun x : ℝ => if L < |x| then x ^ 2 else 0) P.μ := by
  apply P.sq_integrable.mono'
  · exact (Measurable.ite (measurableSet_lt measurable_const continuous_abs.measurable)
      (continuous_id.pow 2).measurable measurable_const).aestronglyMeasurable
  · filter_upwards [] with x
    split_ifs <;> simp [sq_nonneg]

theorem quadraticTail_anti : Antitone P.quadraticTail := by
  intro a b hab
  apply integral_mono (P.tail_integrable b) (P.tail_integrable a)
  intro x
  by_cases h : b < |x|
  · simp [h, hab.trans_lt h]
  · simp only [h, if_false]
    split_ifs <;> positivity

def residual (z x : ℝ) : ℝ := max (|x| - z) 0

theorem residual_bounds {z : ℝ} (hz : 0 ≤ z) (x : ℝ) :
    0 ≤ residual z x ∧ residual z x ≤ |x| :=
  ⟨le_max_right _ _, max_le (sub_le_self _ hz) (abs_nonneg _)⟩

theorem residual_sq_le_tail {z : ℝ} (hz : 0 ≤ z) (x : ℝ) :
    residual z x ^ 2 ≤ if z < |x| then x ^ 2 else 0 := by
  split_ifs with h
  · obtain ⟨h₀,h₁⟩ := residual_bounds hz x
    exact (pow_le_pow_left₀ h₀ h₁ 2).trans_eq (sq_abs x)
  · simp [residual, max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]

theorem integrable_of_bound {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ x, 0 ≤ f x ∧ f x ≤ |x|) : Integrable f P.μ := by
  refine ((integrable_const (1 : ℝ)).add P.sq_integrable).mono' hf.aestronglyMeasurable ?_
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_nonneg (h x).1]
  change f x ≤ 1 + x ^ 2
  nlinarith only [(h x).2, sq_abs x, sq_nonneg (|x| - 1)]

theorem residual_integrable {z : ℝ} (hz : 0 ≤ z) : Integrable (residual z) P.μ :=
  P.integrable_of_bound (by unfold residual; fun_prop) (residual_bounds hz)

theorem residual_sq_integrable {z : ℝ} (hz : 0 ≤ z) :
    Integrable (fun x => residual z x ^ 2) P.μ := by
  have h : Continuous (fun x => residual z x ^ 2) := by unfold residual; fun_prop
  refine (P.tail_integrable z).mono' h.aestronglyMeasurable ?_
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact residual_sq_le_tail hz x

theorem residual_integral_eq {z : ℝ} (hz : 0 ≤ z) :
    (∫ x, residual z x ∂P.μ) = P.test false z + P.test true z := by
  have h₁ : Integrable (fun x : ℝ => max (x-z) 0) P.μ :=
    P.integrable_of_bound (by fun_prop) (fun x => ⟨le_max_right _ _,
      max_le ((sub_le_self _ hz).trans (le_abs_self x)) (abs_nonneg x)⟩)
  have h₂ : Integrable (fun x : ℝ => max (-x-z) 0) P.μ :=
    P.integrable_of_bound (by fun_prop) (fun x => ⟨le_max_right _ _,
      max_le ((sub_le_self _ hz).trans (neg_le_abs x)) (abs_nonneg x)⟩)
  change _ = (∫ x, max (x-z) 0 ∂P.μ) + (∫ x, max (-x-z) 0 ∂P.μ)
  rw [← integral_add h₁ h₂]
  apply integral_congr_ae
  filter_upwards [] with x
  unfold residual
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, max_eq_right (show -x-z ≤ 0 by linarith), add_zero]
  · rw [abs_of_nonpos hx, max_eq_right (show x-z ≤ 0 by linarith), zero_add]

end Law
end
end ZilberPink.Transport
