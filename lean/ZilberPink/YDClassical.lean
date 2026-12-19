import ZilberPink.YDGradient
import ZilberPink.YDDirectional
import Mathlib.Analysis.InnerProductSpace.Laplacian

/-!
# The classical reciprocal Laplacian in conformal coordinates
-/

namespace ZilberPink.Energy.Weak

open Function Filter
open scoped Topology ContDiff

noncomputable section

variable {f : ℂ → ℝ} {x : ℂ}

theorem lap_eq_laplacian (hf : ContDiffAt ℝ 2 f x) : lap f x = _root_.Laplacian.laplacian f x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hv (v : ℂ) : partialDeriv v (partialDeriv v f) x = iteratedFDeriv ℝ 2 f x ![v,v] := by
    let L : (ℂ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
    have he : partialDeriv v f = L ∘ fderiv ℝ f := rfl
    rw [he,partialDeriv,(L.hasFDerivAt.comp x hd.hasFDerivAt).fderiv,iteratedFDeriv_two_apply]
    rfl
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane,lap,hv,hv]

private theorem second_reciprocal (hf : ContDiffAt ℝ 2 f x) (hp : 0 < f x) (v : ℂ) :
    partialDeriv v (partialDeriv v (reciprocal ∘ f)) x =
      (f x * partialDeriv v (partialDeriv v f) x - 2*(partialDeriv v f x)^2)/(f x)^3 := by
  let a := fun t : ℝ => 1/t^2
  have he : partialDeriv v (reciprocal ∘ f) =ᶠ[𝓝 x] (a ∘ f) * partialDeriv v f := by
    filter_upwards [hf.eventually (by simp),hf.continuousAt.eventually (lt_mem_nhds hp)] with y hy hp'
    have h := (hasDerivAt_reciprocal hp').comp_hasFDerivAt y ((hy.differentiableAt (by norm_num)).hasFDerivAt)
    simp only [partialDeriv,h.fderiv,ContinuousLinearMap.smul_apply,smul_eq_mul,Pi.mul_apply,comp_apply,a]
  have ha : HasDerivAt a (-2/(f x)^3) (f x) := by
    convert (hasDerivAt_const (f x) (1:ℝ)).fun_div ((hasDerivAt_id' (f x)).fun_pow 2) (pow_ne_zero _ hp.ne') using 1
    field_simp
    ring
  have hd : DifferentiableAt ℝ (partialDeriv v f) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt one_ne_zero
  have h := (ha.comp_hasFDerivAt x (hf.differentiableAt (by norm_num)).hasFDerivAt).mul hd.hasFDerivAt
  rw [partialDeriv,he.fderiv_eq,h.fderiv]
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,smul_eq_mul,partialDeriv,comp_apply,a]
  field_simp
  ring

theorem lap_reciprocal_nonnegative (hf : ContDiffAt ℝ 2 f x) (hp : 0 < f x)
    (hv : 2 * (partialDeriv 1 f x ^ 2 + partialDeriv Complex.I f x ^ 2) ≤ f x * lap f x) :
    0 ≤ lap (reciprocal ∘ f) x := by
  rw [lap,second_reciprocal hf hp,second_reciprocal hf hp,← add_div]
  unfold lap at hv
  exact div_nonneg (by linarith) (by positivity)

end
end ZilberPink.Energy.Weak
