import ZilberPink.RegularSingularBound
import ZilberPink.RegularSingularSeries
import ZilberPink.DiskGaugeAgreement

/-! A logarithmic matrix system with normalized exponents has a holomorphic gauge to its constant residue. -/

namespace ZilberPink.Fuchsian.RegularSingular

open Set Filter Function Matrix Coordinates LogDegree
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

open FormalMultilinearSeries
variable {B : ℂ → Mat r}

theorem exists_normalized_frame (hB : AnalyticAt ℂ B 0) (h₀ : UnitSpectrum (B 0)) :
    ∃ Y : ℂ → Mat r, AnalyticAt ℂ Y 0 ∧ Y 0 = 1 ∧
      ∀ᶠ z in 𝓝[≠] (0:ℂ), (Y z).det ≠ 0 ∧
        DiskFlow.Between (fun t => t⁻¹ • B 0) (fun t => t⁻¹ • B t) Y z := by
  obtain ⟨p,hp⟩ := hB
  have he : p.coeff 0 = B 0 := hp.coeff_zero 1
  have hA : UnitSpectrum (p.coeff 0) := he.symm ▸ h₀
  let q := series (coefficients p.coeff)
  have hq : 0 < q.radius := by
    obtain ⟨R,hR,hp'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.radius_pos
    have hR' : 0 < (R:ℝ) := by exact_mod_cast hR
    have hs := p.summable_norm_mul_pow hp'
    simp only [norm_apply_eq_norm_coef] at hs
    obtain ⟨K,_,hK⟩ := bounded_coefficients hA hR' hs
    apply hR.trans_le (q.le_radius_of_bound K ?_)
    simpa only [norm_apply_eq_norm_coef,q,series_coeff] using hK
  let Y := q.sum
  have hy := (q.hasFPowerSeriesOnBall hq).hasFPowerSeriesAt
  have hy' : AnalyticAt ℂ Y 0 := hy.analyticAt
  have hY : Y 0 = 1 := by
    exact (hy.coeff_zero 1).symm.trans (show q.coeff 0 = 1 by simp [q])
  have hd : (Y 0).det ≠ 0 := by rw [hY,det_one];exact one_ne_zero
  refine ⟨Y,hy',hY,?_⟩
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [hy'.eventually_analyticAt,(continuous_id.matrix_det.continuousAt.comp hy'.continuousAt).eventually_ne hd,
    product_sum hp hy,hasFPowerSeriesAt_iff.mp hy,euler_sum hy] with z hz hd hprod hv hd' hn
  rw [zero_add] at hv
  have hf := hprod.sub (hv.mul_right (B 0))
  have hg : z • deriv Y z = B z * Y z - Y z * B 0 := by
    apply hd'.unique
    refine hf.congr_fun fun n => ?_
    simp only [q,series_coeff,convolution hA,he,smul_sub,smul_mul_assoc]
  refine ⟨hd,hz.differentiableAt.hasDerivAt.congr_deriv ?_⟩
  change deriv Y z = (z⁻¹ • B z) * Y z - Y z * (z⁻¹ • B 0)
  rw [smul_mul_assoc,mul_smul_comm,←smul_sub,←hg,inv_smul_smul₀ (show z ≠ 0 from hn)]

end
end ZilberPink.Fuchsian.RegularSingular
