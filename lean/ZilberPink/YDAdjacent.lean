import ZilberPink.YDLipschitz

/-!
# Comparing disk averages in adjacent charts

The two functions need only agree in the overlap.
The bound is independent of the radii and of the
Lipschitz constants.
-/

namespace ZilberPink.Energy.Disk.Next

open Set Filter MeasureTheory

variable {D E : Disk} {f g : ℂ → ℝ}

theorem mean_le_of_variation (h : D.Next E) (he : EqOn f g (D.lens E).region)
    (hf : Integrable f D.prob) (hg : Integrable g E.prob) {x y : ℝ}
    (hx : (∫ t, |f t - (∫ u, f u ∂D.prob)| ∂D.prob) ≤ x)
    (hy : (∫ t, |g t - (∫ u, g u ∂E.prob)| ∂E.prob) ≤ y) :
    |(∫ t, f t ∂D.prob) - (∫ t, g t ∂E.prob)| ≤ 16 * (x+y) := by
  let L := D.lens E
  have hl : (∫ t, f t ∂L.prob) = ∫ t, g t ∂L.prob :=
    integral_congr_ae (L.carried.mono fun _ ht => he ht)
  have ha := (lens_deviation (by norm_num : (0 : ℝ) ≤ 16) h.lens_le.1 hf).trans
    (mul_le_mul_of_nonneg_left hx (by norm_num))
  have hb := (lens_deviation (by norm_num : (0 : ℝ) ≤ 16) h.lens_le.2 hg).trans
    (mul_le_mul_of_nonneg_left hy (by norm_num))
  rw [hl, abs_sub_comm] at ha
  exact (abs_sub_le _ (∫ t, g t ∂L.prob) _).trans ((add_le_add ha hb).trans_eq (mul_add ..).symm)

theorem mean_le (h : D.Next E) (he : EqOn f g (D.lens E).region)
    (hf : ∀ z ∈ D.region, ContDiffAt ℝ 1 f z) (hg : ∀ z ∈ E.region, ContDiffAt ℝ 1 g z) :
    |(∫ t, f t ∂D.prob) - (∫ t, g t ∂E.prob)| ≤
      128 * (Real.sqrt (∫ t in D.region, ‖fderiv ℝ f t‖^2) + Real.sqrt (∫ t in E.region, ‖fderiv ℝ g t‖^2)) := by
  refine (h.mean_le_of_variation he (D.integrable fun _ ht => (hf _ ht).continuousAt.continuousWithinAt)
    (E.integrable fun _ ht => (hg _ ht).continuousAt.continuousWithinAt) (D.poincare hf) (E.poincare hg)).trans_eq ?_
  ring

theorem mean_le_lipschitz (h : D.Next E) (he : EqOn f g (D.lens E).region)
    {K K' : NNReal} (hf : LipschitzOnWith K f D.region) (hg : LipschitzOnWith K' g E.region) :
    |(∫ t, f t ∂D.prob) - (∫ t, g t ∂E.prob)| ≤
      128 * (Real.sqrt (∫ t in D.region, ‖fderiv ℝ f t‖^2) + Real.sqrt (∫ t in E.region, ‖fderiv ℝ g t‖^2)) := by
  refine (h.mean_le_of_variation he (D.integrable hf.continuousOn) (E.integrable hg.continuousOn)
    (D.poincare_lipschitzOn hf) (E.poincare_lipschitzOn hg)).trans_eq ?_
  ring

end ZilberPink.Energy.Disk.Next
