import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Growth along a radial segment

Use log radius as the affine parameter. The logarithmic
derivative estimate then has a constant coefficient.
-/

namespace ZilberPink.Fuchsian

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℂ → E}

theorem radial_bound {p v : ℂ} {T K : ℝ}
    (h : ∀ t ∈ Icc (0:ℝ) 1, let z := p + Real.exp (T * (1-t)) • v
      DifferentiableAt ℂ f z ∧ ‖z-p‖ * ‖deriv f z‖ ≤ K * ‖f z‖) :
    ‖f (p + v)‖ ≤ ‖f (p + Real.exp T • v)‖ * Real.exp (K * |T|) := by
  let u := fun t : ℝ => p + Real.exp (T * (1-t)) • v
  have hu (t) : HasDerivAt u ((-T) • (u t - p)) t := by
    have hh := ((((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).const_mul T).exp.smul_const v).const_add p
    simpa only [u, add_sub_cancel_left, smul_smul, zero_sub, mul_neg, mul_one, mul_comm (Real.exp _),
      id_eq, Pi.sub_apply] using hh
  let w := fun t => ((-T) • (u t - p)) • deriv f (u t)
  have he (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt (f ∘ u) (w t) t := by
    exact (((h t ht).1.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t (hu t))
  have hb (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) : ‖w t‖ ≤ K * |T| * ‖(f ∘ u) t‖ + 0 := by
    simp only [w,norm_smul,Real.norm_eq_abs,abs_neg,Function.comp_apply,add_zero]
    rw [mul_assoc, mul_comm K, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h t (Ico_subset_Icc_self ht)).2 (abs_nonneg _)
  have hh := norm_le_gronwallBound_of_norm_deriv_right_le
    (fun t ht => (he t ht).continuousAt.continuousWithinAt)
    (fun t ht => (he t (Ico_subset_Icc_self ht)).hasDerivWithinAt) le_rfl hb 1 ⟨zero_le_one,le_rfl⟩
  simpa only [gronwallBound_ε0,Function.comp_apply,u,sub_self,mul_zero,Real.exp_zero,one_smul,
    sub_zero,mul_one] using hh

end ZilberPink.Fuchsian
