import ZilberPink.YHCartan
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Energy controls the logarithm of each vector norm
-/

namespace ZilberPink.Energy.Hermitian

open Matrix
open scoped Matrix.Norms.Elementwise ComplexOrder

variable {r : ℕ} {H : ℂ → Mat r} {v : Vec r} {z : ℂ}

noncomputable def density (H : ℂ → Mat r) (z : ℂ) : ℝ :=
  cartanSq (H z) (fderiv ℝ H z 1) + cartanSq (H z) (fderiv ℝ H z Complex.I)

theorem density_nonneg (hh : (H z).PosDef) : 0 ≤ density H z :=
  add_nonneg (cartanSq_nonneg hh _) (cartanSq_nonneg hh _)

theorem logNorm_smooth (ha : ContDiffAt ℝ 1 H z) (hh : (H z).PosDef) (hv : v ≠ 0) :
    ContDiffAt ℝ 1 (fun t => logNorm (H t) v) z :=
  (((qForm v).contDiff.contDiffAt.comp z ha).log (qForm_pos hh hv).ne').div_const _

theorem logNorm_direction (ha : DifferentiableAt ℝ H z) (hh : (H z).PosDef) (hv : v ≠ 0) (u : ℂ) :
    |fderiv ℝ (fun t => logNorm (H t) v) z u| ≤ Real.sqrt (cartanSq (H z) (fderiv ℝ H z u)) / 2 := by
  let q := qForm v (H z)
  let d := qForm v (fderiv ℝ H z u)
  let E := cartanSq (H z) (fderiv ℝ H z u)
  have hq : 0 < q := qForm_pos hh hv
  have hE : 0 ≤ E := cartanSq_nonneg hh _
  have hb : |d| ≤ Real.sqrt E * q := by
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hq.le)).mp
    rw [sq_abs, mul_pow, Real.sq_sqrt hE]
    exact qForm_cartan_sq_le hh _ v
  have hf := (((qForm v).hasFDerivAt.comp z ha.hasFDerivAt).log hq.ne').mul_const (2 : ℝ)⁻¹
  have he : fderiv ℝ (fun t => logNorm (H t) v) z u = d / q / 2 := by
    simp only [logNorm, div_eq_mul_inv]
    simp only [Function.comp_apply] at hf
    rw [hf.fderiv]
    change (2 : ℝ)⁻¹ * (q⁻¹ * d) = _
    ring
  rw [he, abs_div, abs_div, abs_of_pos hq, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ hq).mpr hb) (by norm_num)

end ZilberPink.Energy.Hermitian
