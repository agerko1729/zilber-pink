import ZilberPink.QPDisks

/-!
# Avoiding countably many finite lists of disks at a prescribed radius
-/

namespace ZilberPink.Separation

open Set Filter MeasureTheory
open scoped Topology ENNReal

theorem exists_avoiding_disks_all (Z : ℕ → Finset ℂ) (ρ : ℕ → ℝ) {r : ℝ} (hr : 0 < r)
    (h : ∀ k, (Z k).card * ρ k ≤ r * (2 : ℝ)⁻¹ ^ k) (x : ℂ) :
    ∃ y : ℂ, dist y x < 4*r ∧ ∀ k, ∀ z ∈ Z k, ρ k ≤ dist y z := by
  let S := fun k => ⋃ z ∈ Z k, Metric.ball (z.re - x.re) (ρ k)
  have hm (k) : volume (S k) ≤ ENNReal.ofReal (2*r) * (2⁻¹ : ℝ≥0∞) ^ k := calc
    _ ≤ ∑ z ∈ Z k, volume (Metric.ball (z.re - x.re) (ρ k)) := measure_biUnion_finset_le _ _
    _ = ENNReal.ofReal (2 * ((Z k).card * ρ k)) := by
      simp only [Real.volume_ball, Finset.sum_const]
      rw [← ENNReal.ofReal_nsmul, nsmul_eq_mul, mul_left_comm]
    _ ≤ ENNReal.ofReal (2 * (r * (2 : ℝ)⁻¹ ^ k)) := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (h k) (by norm_num))
    _ = _ := by
      rw [← mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num)]
      norm_num

  have hlt : volume (⋃ k, S k) < volume (Metric.ball (0:ℝ) (4*r)) := by
    refine ((measure_iUnion_le S).trans (ENNReal.tsum_le_tsum hm)).trans_lt ?_
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two, Real.volume_ball,
      ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr
    linarith
  obtain ⟨y,hy,hz⟩ := not_subset.mp (show ¬ Metric.ball (0:ℝ) (4*r) ⊆ ⋃ k, S k from
    fun h => hlt.not_ge (measure_mono h))
  refine ⟨x + (y : ℂ), by simpa [dist_eq_norm] using hy, ?_⟩
  intro k z hmem
  have hk : y ∉ S k := fun h => hz (mem_iUnion.mpr ⟨k,h⟩)
  have hd : ρ k ≤ dist y (z.re - x.re) := le_of_not_gt fun h =>
    hk (mem_iUnion₂.mpr ⟨z,hmem,h⟩)
  refine hd.trans ?_
  rw [Real.dist_eq, dist_eq_norm, show y - (z.re - x.re) = (x + (y : ℂ) - z).re by
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re]
    ring]
  exact Complex.abs_re_le_norm _


end ZilberPink.Separation
