import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension
import ZilberPink.PeriodFrame
import Mathlib.Analysis.Calculus.FDeriv.Bilinear

/-!
# Differentiating the inverse frame at the identity

The elementwise matrix norm need not be submultiplicative.
We differentiate the product using finite dimensionality.
-/

namespace ZilberPink.Coordinates

open Module Filter
open scoped Matrix.Norms.Elementwise Topology

variable {r : ℕ}

theorem analytic_inv_frame_at {A : Mat r} (hA : A.det ≠ 0) :
    AnalyticAt ℂ (fun R : Mat r => R⁻¹) A := by
  let e := (finBasis ℂ (Mat r)).equivFun.toContinuousLinearEquiv
  let F := fun t => A + e.symm t
  let q := fun R => e (R - A)
  have hf : AnalyticAt ℂ F 0 := analyticAt_const.add (e.symm.toContinuousLinearMap.analyticAt _)
  have hq : AnalyticAt ℂ q A :=
    (e.toContinuousLinearMap.analyticAt _).comp (analyticAt_id.sub analyticAt_const)
  have hm : ∀ i j, AnalyticAt ℂ (fun t => F t i j) 0 :=
    fun i => analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hf i)
  have ha : AnalyticAt ℂ (fun t => (F t)⁻¹) 0 := by
    change AnalyticAt ℂ (fun t i j => (F t)⁻¹ i j) 0
    exact analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr (analytic_inverse_frame hm (by simpa [F] using hA) i)
  simpa [Function.comp_def, F, q] using ha.comp_of_eq hq (by simp [q])

theorem fderiv_inverse_one (X : Mat r) : fderiv ℂ (fun A : Mat r => A⁻¹) 1 X = -X := by
  let B : Mat r →L[ℂ] Mat r →L[ℂ] Mat r := LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (LinearMap.mul ℂ (Mat r)))
  have hi := hasFDerivAt_id (𝕜 := ℂ) (1 : Mat r)
  have hf := (analytic_inv_frame_at (A := (1 : Mat r)) (by simp)).differentiableAt.hasFDerivAt
  have he : (fun A : Mat r => A * A⁻¹) =ᶠ[𝓝 1] fun _ => 1 := by
    filter_upwards [continuous_id.matrix_det.continuousAt.eventually_ne
      (show (1 : Mat r).det ≠ 0 by simp)] with A hA
    exact A.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hA)
  have h := DFunLike.congr_fun (B.hasFDerivAt_of_bilinear hi hf).fderiv X
  change fderiv ℂ (fun A : Mat r => A * A⁻¹) 1 X =
    1 * fderiv ℂ (fun A : Mat r => A⁻¹) 1 X + X * 1⁻¹ at h
  rw [he.fderiv_eq, fderiv_const_apply, inv_one, one_mul, mul_one] at h
  exact eq_neg_of_add_eq_zero_left h.symm

theorem deriv_bilinear_inverse {u : ℕ} (L : Mat r →L[ℂ] Mat r →L[ℂ] Mat u) (X : Mat r) :
    fderiv ℂ (fun A => L A A⁻¹) 1 X = L X 1 - L 1 X := by
  have hi := hasFDerivAt_id (𝕜 := ℂ) (1 : Mat r)
  have hf := (analytic_inv_frame_at (A := (1 : Mat r)) (by simp)).differentiableAt.hasFDerivAt
  have h := DFunLike.congr_fun (L.hasFDerivAt_of_bilinear hi hf).fderiv X
  change fderiv ℂ (fun A => L A A⁻¹) 1 X =
    L 1 (fderiv ℂ (fun A : Mat r => A⁻¹) 1 X) + L X 1⁻¹ at h
  rw [inv_one, fderiv_inverse_one, map_neg, add_comm, ← sub_eq_add_neg] at h
  exact h

end ZilberPink.Coordinates
