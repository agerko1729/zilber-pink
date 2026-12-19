import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Norm

/-!
# One integrable majorant at zero and at infinity
-/

namespace ZilberPink.Energy.Hermitian

open MeasureTheory Set

noncomputable def depth (p z : ℂ) : ℝ := Real.sqrt (1 + Real.log ‖z - p‖ ^ 2)

theorem depth_sq (p z : ℂ) : depth p z ^ 2 = 1 + Real.log ‖z - p‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem depth_one_le (p z : ℂ) : 1 ≤ depth p z := by
  exact Real.sqrt_one.ge.trans (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))

noncomputable def endBound (p z : ℂ) := ((‖z - p‖ * depth p z) ^ 2)⁻¹

private theorem integrable_radial :
    Integrable (fun z : ℂ => (‖z‖ ^ 2 * (1 + Real.log ‖z‖ ^ 2))⁻¹) := by
  let f := fun t : ℝ => (t ^ 2 * (1 + Real.log t ^ 2))⁻¹
  have he : ∀ x ∈ Ioi (0 : ℝ), HasDerivWithinAt Real.log x⁻¹ (Ioi 0) x :=
    fun x hx => (Real.hasDerivAt_log (ne_of_gt hx)).hasDerivWithinAt
  have hh := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi he Real.strictMonoOn_log.injOn
    (fun x => (1 + x ^ 2)⁻¹)).mp integrable_inv_one_add_sq.integrableOn
  apply (integrable_fun_norm_addHaar (volume : Measure ℂ) (f := f)).mpr
  refine hh.congr_fun ?_ measurableSet_Ioi
  intro x hx
  have hp : 0 < x := hx
  simp only [f, Complex.finrank_real_complex, Nat.reduceSub, pow_one, smul_eq_mul,
    abs_of_pos (inv_pos.mpr hp)]
  field_simp

theorem integrable_endBound (p : ℂ) : Integrable (endBound p) := by
  have he : endBound p = fun z => (‖z - p‖ ^ 2 * (1 + Real.log ‖z - p‖ ^ 2))⁻¹ := by
    funext z
    rw [endBound, mul_pow, depth_sq]
  rw [he]
  exact integrable_radial.comp_sub_right p

end ZilberPink.Energy.Hermitian
