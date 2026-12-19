import ZilberPink.YHSpectrum
import ZilberPink.MetricCompact
import Mathlib.Analysis.Matrix.Normed

/-!
# The logarithm of the norm in a Hermitian metric
-/

namespace ZilberPink.Energy.Hermitian

open Matrix MetricCompact
open scoped ComplexOrder Matrix.Norms.Elementwise

variable {r : ℕ}

noncomputable def qForm (v : Vec r) : Mat r →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun H => quadratic H v
      map_add' := by intros; simp [quadratic, add_mulVec, dotProduct_add]
      map_smul' := by intros; simp [quadratic, smul_mulVec, dotProduct_smul] }

theorem qForm_pos {H : Mat r} (hh : H.PosDef) {v : Vec r} (hv : v ≠ 0) : 0 < qForm v H :=
  (Complex.lt_def.mp (hh.dotProduct_mulVec_pos hv)).1

theorem qForm_change (B H : Mat r) (v : Vec r) : qForm v (Bᴴ * H * B) = qForm (B.mulVec v) H := by
  change quadratic _ _ = quadratic _ _
  rw [quadratic, quadratic, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, star_mulVec]

theorem qForm_one (v : Vec r) : qForm v 1 = ∑ i, ‖v i‖ ^ 2 := by
  change quadratic _ _ = _
  rw [quadratic, one_mulVec, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.star_apply, mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]

theorem qForm_scale (a : ℂ) (H : Mat r) (v : Vec r) : qForm (a • v) H = ‖a‖ ^ 2 * qForm v H := by
  change quadratic _ _ = _ * quadratic _ _
  rw [quadratic, quadratic, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, ← mul_assoc, mul_comm (star a), Complex.star_def, Complex.mul_conj,
    Complex.sq_norm]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

noncomputable def logNorm (H : Mat r) (v : Vec r) : ℝ := Real.log (qForm v H) / 2

theorem logNorm_homogeneous {H : Mat r} (hh : H.PosDef) : LogHomogeneous (logNorm H) := by
  intro a ha v hv
  rw [logNorm, logNorm, qForm_scale,
    Real.log_mul (pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)) (qForm_pos hh hv).ne', Real.log_pow]
  ring

end ZilberPink.Energy.Hermitian
