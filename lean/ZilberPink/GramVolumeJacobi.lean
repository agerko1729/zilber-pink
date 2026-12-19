import ZilberPink.MDTrace
import ZilberPink.YHNorm

namespace ZilberPink.GramVolume

open Set Function Filter
open scoped Topology
noncomputable section

open Energy.Hermitian Matrix
open scoped Matrix.Norms.Elementwise
variable {r : ℕ}

def logdet (A : Mat r) := Real.log ‖A.det‖ / 2

private theorem analytic_det : AnalyticAt ℂ (fun T : Mat r => T.det) 1 :=
  (Coordinates.FrameRegular.det (A := fun T : Mat r => T) Coordinates.FrameRegular.entry).analyticAt (by simp)

private theorem slit : (1 : Matrix (Fin r) (Fin r) ℂ).det ∈ Complex.slitPlane := by simp

private theorem smooth_one : ContDiffAt ℝ 1 (logdet (r := r)) 1 := by
  have h : ContDiffAt ℂ 1 (fun T : Mat r => Complex.log T.det) 1 :=
    (Complex.contDiffAt_log slit).comp _ analytic_det.contDiffAt
  unfold logdet
  simpa only [Function.comp_apply,Complex.reCLM_apply,Complex.log_re] using
    ((Complex.reCLM.contDiff.contDiffAt.comp _ (h.restrict_scalars ℝ)).div_const 2)

private theorem trace_one (X : Mat r) : fderiv ℝ logdet 1 X = X.trace.re/2 := by
  have h := ((Complex.hasDerivAt_log (slit (r := r))).comp_hasFDerivAt 1
    analytic_det.differentiableAt.hasFDerivAt).restrictScalars ℝ
  have hd := ((Complex.reCLM.hasFDerivAt.comp 1 h).mul_const (2:ℝ)⁻¹).fderiv
  simp only [Function.comp_apply,Complex.reCLM_apply,Complex.log_re,← div_eq_mul_inv] at hd
  change fderiv ℝ logdet 1 = _ at hd
  rw [hd,det_one,inv_one,one_smul]
  change (2:ℝ)⁻¹ * (fderiv ℂ (fun T : Mat r => T.det) 1 X).re = _
  rw [Coordinates.fderiv_det_one]
  ring

private def leftMul (A : Mat r) : Mat r →L[ℝ] Mat r :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => A*X
      map_add' := mul_add A
      map_smul' := fun c X => mul_smul_comm c A X }

private theorem translate {H : Mat r} (h : IsUnit H.det) :
    logdet =ᶠ[𝓝 H] fun A => logdet H + logdet (leftMul H⁻¹ A) := by
  have hc : Continuous (fun T : Mat r => T.det) := by fun_prop
  filter_upwards [hc.continuousAt.eventually_ne h.ne_zero] with A hA
  have he : H * leftMul H⁻¹ A = A := by
    change H*(H⁻¹*A) = _
    rw [← mul_assoc,mul_nonsing_inv _ h,one_mul]
  have hn : (leftMul H⁻¹ A).det ≠ 0 := by
    intro hk
    rw [← he,det_mul,hk,mul_zero] at hA
    exact hA rfl
  unfold logdet
  conv_lhs => rw [← he,det_mul,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr h.ne_zero) (norm_ne_zero_iff.mpr hn)]
  exact add_div ..

theorem smooth_logdet {H : Mat r} (h : IsUnit H.det) : ContDiffAt ℝ 1 logdet H := by
  have he : leftMul H⁻¹ H = 1 := nonsing_inv_mul _ h
  have ha : ContDiffAt ℝ 1 logdet (leftMul H⁻¹ H) := he.symm ▸ smooth_one
  exact (contDiffAt_const.add (ha.comp H (leftMul H⁻¹).contDiff.contDiffAt)).congr_of_eventuallyEq (translate h)

/-- Jacobi's formula in real coordinates. -/
theorem derivative_logdet {H : Mat r} (h : IsUnit H.det) (X : Mat r) :
    fderiv ℝ logdet H X = (H⁻¹ * X).trace.re/2 := by
  have he : leftMul H⁻¹ H = 1 := nonsing_inv_mul _ h
  have hf : HasFDerivAt logdet (fderiv ℝ logdet 1) (leftMul H⁻¹ H) := by
    rw [he]
    exact (smooth_one.differentiableAt one_ne_zero).hasFDerivAt
  have hd := hf.comp H (leftMul H⁻¹).hasFDerivAt
  have hg := DFunLike.congr_fun ((hd.const_add _).congr_of_eventuallyEq (translate h)).fderiv X
  exact hg.trans (trace_one (H⁻¹ * X))

end
end ZilberPink.GramVolume
