import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Avoiding summably small disks

Even on a horizontal line through any prescribed complex
center, almost every point avoids all the disks at every
sufficiently large scale.
-/

namespace ZilberPink.Separation

open Set Filter MeasureTheory
open scoped Topology ENNReal

theorem avoid_disks_ae (Z : ℕ → Finset ℂ) (ρ : ℕ → ℝ)
    (h : ∀ k, (Z k).card * ρ k ≤ (2 : ℝ)⁻¹ ^ k) (x : ℂ) :
    ∀ᵐ y : ℝ, ∀ᶠ k in atTop, ∀ z ∈ Z k, ρ k ≤ dist (x + (y : ℂ)) z := by
  let S := fun k => ⋃ z ∈ Z k, Metric.ball (z.re - x.re) (ρ k)
  have hm (k) : volume (S k) ≤ 2 * (2⁻¹ : ℝ≥0∞) ^ k := calc
    _ ≤ ∑ z ∈ Z k, volume (Metric.ball (z.re - x.re) (ρ k)) := measure_biUnion_finset_le _ _
    _ = ENNReal.ofReal (2 * ((Z k).card * ρ k)) := by
      simp only [Real.volume_ball, Finset.sum_const]
      rw [← ENNReal.ofReal_nsmul, nsmul_eq_mul, mul_left_comm]
    _ ≤ ENNReal.ofReal (2 * ((2 : ℝ)⁻¹ ^ k)) := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (h k) (by norm_num))
    _ = _ := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num)]
      norm_num
  have hs : (∑' k, volume (S k)) ≠ ∞ := by
    refine ne_of_lt ((ENNReal.tsum_le_tsum hm).trans_lt ?_)
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
    norm_num
  filter_upwards [ae_eventually_notMem hs] with y hy
  filter_upwards [hy] with k hk z hz
  have hd : ρ k ≤ dist y (z.re - x.re) := le_of_not_gt fun h =>
    hk (mem_iUnion₂.mpr ⟨z,hz,h⟩)
  refine hd.trans ?_
  rw [Real.dist_eq, dist_eq_norm, show y - (z.re - x.re) = (x + (y : ℂ) - z).re by
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re]
    ring]
  exact Complex.abs_re_le_norm _

theorem exists_avoiding_disks (Z : ℕ → Finset ℂ) (ρ : ℕ → ℝ)
    (h : ∀ k, (Z k).card * ρ k ≤ (2 : ℝ)⁻¹ ^ k) (x : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : ℂ, dist y x < ε ∧ ∀ᶠ k in atTop, ∀ z ∈ Z k, ρ k ≤ dist y z := by
  have hd := Measure.dense_of_ae (avoid_disks_ae Z ρ h x)
  obtain ⟨y,hy,he⟩ := hd.exists_mem_open Metric.isOpen_ball (Metric.nonempty_ball.mpr hε : (Metric.ball (0 : ℝ) ε).Nonempty)
  exact ⟨x + (y : ℂ), by simpa [dist_eq_norm] using he, hy⟩

end ZilberPink.Separation
