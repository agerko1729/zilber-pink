import Mathlib.Analysis.Polynomial.MahlerMeasure

/-!
# Clustering roots near a point

A pair of close roots contributes to the negative
logarithm of the discriminant. The product of their
logarithmic distances is bounded by the depth of
the disk times that contribution.
-/

namespace ZilberPink.Precision.LineApprox

open Polynomial
noncomputable section

def depth (t x : ℂ) : ℝ := max 0 (-Real.log ‖t-x‖)

def growth (x : ℂ) : ℝ := Real.log (max 1 ‖x‖)

theorem depth_nonneg (t x : ℂ) : 0 ≤ depth t x := le_max_left _ _

theorem growth_nonneg (x : ℂ) : 0 ≤ growth x := Real.log_nonneg (le_max_left _ _)

theorem depth_le {L : ℝ} (hL : 0 ≤ L) {t x : ℂ} (hx : Real.exp (-L) ≤ ‖t-x‖) : depth t x ≤ L := by
  refine max_le hL ?_
  have h := Real.log_le_log (Real.exp_pos _) hx
  rw [Real.log_exp] at h
  exact neg_le.mpr h

private theorem log_two_le : Real.log 2 ≤ 1 := by
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]

private theorem separation (x y : ℂ) (h : x ≠ y) :
    Real.log ‖x-y‖ ≤ 1 + growth x + growth y := by
  let u := max 1 ‖x‖
  let v := max 1 ‖y‖
  have hu : 1 ≤ u := le_max_left _ _
  have hv : 1 ≤ v := le_max_left _ _
  have hw : ‖x-y‖ ≤ 2*u*v := calc
    _ ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _
    _ ≤ u + v := add_le_add (le_max_right _ _) (le_max_right _ _)
    _ ≤ _ := by nlinarith
  have ht := Real.log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr h)) hw
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity)] at ht
  change Real.log ‖x-y‖ ≤ 1 + Real.log u + Real.log v
  linarith only [ht,log_two_le]

private theorem min_depth (t x y : ℂ) (h : x ≠ y) :
    min (depth t x) (depth t y) ≤ 1 + growth x + growth y - Real.log ‖x-y‖ := by
  have hs := separation x y h
  suffices hh : ∀ (x y : ℂ), x ≠ y → ‖t-x‖ ≤ ‖t-y‖ → -Real.log ‖t-y‖ ≤ 1 - Real.log ‖x-y‖ by
    rcases le_total ‖t-x‖ ‖t-y‖ with he | he
    · apply (min_le_right _ _).trans
      exact max_le (sub_nonneg.mpr hs) (by linarith [hh x y h he,growth_nonneg x,growth_nonneg y])
    · apply (min_le_left _ _).trans
      have hv := hh y x h.symm he
      rw [norm_sub_rev y x] at hv
      exact max_le (sub_nonneg.mpr hs) (by linarith [growth_nonneg x,growth_nonneg y])
  intro x y h he
  have hu : ‖x-y‖ ≤ 2 * ‖t-y‖ := by
    have h' := dist_triangle x t y
    rw [dist_comm x t] at h'
    simp only [dist_eq_norm] at h'
    linarith
  have hn := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have ht := Real.log_le_log hn hu
  have hy : ‖t-y‖ ≠ 0 := by linarith
  rw [Real.log_mul (by norm_num) hy] at ht
  linarith only [ht,log_two_le]

theorem depth_product {t x y : ℂ} {L : ℝ} (hx : depth t x ≤ L) (hy : depth t y ≤ L) :
    depth t x * depth t y ≤ L * (1 + growth x + growth y - Real.log ‖x-y‖ +
      if x = y then depth t x else 0) := by
  have ht := (depth_nonneg t x).trans hx
  by_cases h : x = y
  · subst y
    simp only [sub_self,norm_zero,Real.log_zero,sub_zero,if_true]
    exact mul_le_mul hx (by linarith [growth_nonneg x]) (depth_nonneg _ _) ht
  rw [if_neg h,add_zero]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (min_depth t x y h) ht)
  rcases le_total (depth t x) (depth t y) with he | he
  · rw [min_eq_left he,mul_comm]
    exact mul_le_mul_of_nonneg_right hy (depth_nonneg _ _)
  · rw [min_eq_right he]
    exact mul_le_mul_of_nonneg_right hx (depth_nonneg _ _)

end
end ZilberPink.Precision.LineApprox
