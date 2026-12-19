import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.Prod
import ZilberPink.Energy.Integrals

/-!
# Euclidean disk averages and overlaps

Closed disks permit estimates for functions defined on a
neighborhood of the disk. An inscribed disk in the lens
gives a common probability measure for adjacent charts.
-/

namespace ZilberPink.Energy

open Filter MeasureTheory Set Metric
open scoped Topology

noncomputable section

structure Disk where
  center : ℂ
  radius : ℝ
  pos : 0 < radius

namespace Disk

def region (D : Disk) : Set ℂ := closedBall D.center D.radius

def area (D : Disk) : ℝ := D.radius^2 * Real.pi

theorem area_pos (D : Disk) : 0 < D.area := mul_pos (sq_pos_of_pos D.pos) Real.pi_pos

theorem measurable (D : Disk) : MeasurableSet D.region := measurableSet_closedBall

theorem compact (D : Disk) : IsCompact D.region := isCompact_closedBall _ _

theorem volume_region (D : Disk) : volume D.region = ENNReal.ofReal D.area := by
  rw [region, Complex.volume_closedBall, area, ENNReal.ofReal_mul (sq_nonneg _),
    ENNReal.ofReal_pow D.pos.le]
  rw [show Real.pi = (NNReal.pi : ℝ) from rfl, ENNReal.ofReal_coe_nnreal]

def prob (D : Disk) : Measure ℂ := ENNReal.ofReal D.area⁻¹ • volume.restrict D.region

instance (D : Disk) : IsProbabilityMeasure D.prob where
  measure_univ := by
    rw [prob, Measure.smul_apply, Measure.restrict_apply_univ, volume_region,
      smul_eq_mul, ← ENNReal.ofReal_mul (inv_nonneg.mpr D.area_pos.le),
      inv_mul_cancel₀ D.area_pos.ne', ENNReal.ofReal_one]

theorem carried (D : Disk) : ∀ᵐ z ∂D.prob, z ∈ D.region :=
  Measure.ae_smul_measure (ae_restrict_mem D.measurable) _

theorem integral_prob (D : Disk) (f : ℂ → ℝ) :
    (∫ z, f z ∂D.prob) = D.area⁻¹ * (∫ z in D.region, f z) := by
  rw [prob, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr D.area_pos.le), smul_eq_mul]

theorem integrable (D : Disk) {f : ℂ → ℝ} (hf : ContinuousOn f D.region) : Integrable f D.prob :=
  (hf.integrableOn_compact D.compact).smul_measure ENNReal.ofReal_ne_top

theorem subprob {D E : Disk} (hs : D.region ⊆ E.region) {L : ℝ}
    (hL : 0 ≤ L) (ha : E.area ≤ L * D.area) : D.prob ≤ ENNReal.ofReal L • E.prob := by
  have h : D.area⁻¹ ≤ L * E.area⁻¹ := by
    rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ D.area_pos E.area_pos, one_mul]
    exact ha
  unfold prob
  rw [smul_smul, ← ENNReal.ofReal_mul hL]
  refine Measure.le_iff.mpr fun t ht => ?_
  simp only [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply ht]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal h) (measure_mono (inter_subset_inter_right _ hs))

def Next (D E : Disk) : Prop :=
  dist E.center D.center ≤ D.radius / 2 ∧ D.radius / 2 ≤ E.radius ∧ E.radius ≤ 2 * D.radius

def lens (D E : Disk) : Disk := ⟨E.center, D.radius / 2, half_pos D.pos⟩

theorem Next.lens_subset {D E : Disk} (h : D.Next E) :
    (D.lens E).region ⊆ D.region ∩ E.region := by
  intro z hz
  change dist z E.center ≤ D.radius / 2 at hz
  change dist z D.center ≤ D.radius ∧ dist z E.center ≤ E.radius
  refine ⟨?_, hz.trans h.2.1⟩
  linarith [dist_triangle z E.center D.center, h.1]

theorem Next.lens_le {D E : Disk} (h : D.Next E) :
    (D.lens E).prob ≤ ENNReal.ofReal 16 • D.prob ∧ (D.lens E).prob ≤ ENNReal.ofReal 16 • E.prob := by
  have he (F : Disk) (hr : F.radius ≤ 2 * D.radius) : F.area ≤ 16 * (D.lens E).area := by
    change F.radius^2 * Real.pi ≤ 16 * ((D.radius / 2)^2 * Real.pi)
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ Real.pi_pos.le
    nlinarith [F.pos, D.pos]
  exact ⟨subprob (h.lens_subset.trans inter_subset_left) (by norm_num) (he D (by linarith [D.pos])),
    subprob (h.lens_subset.trans inter_subset_right) (by norm_num) (he E h.2.2)⟩

end Disk
end
end ZilberPink.Energy
