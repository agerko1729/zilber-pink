import ZilberPink.ZECircle
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# A punctured disk and its exterior from a half plane

The exponent is chosen so that the horizontal line
through the imaginary unit maps to the given circle.
The period in the affine coordinate can be negative
for an exterior end.
-/

namespace ZilberPink.Energy.Hermitian.EndCover

open Set

def upper : Set ℂ := {z | 0 < z.im}

theorem isOpen_upper : IsOpen upper := isOpen_lt continuous_const Complex.continuous_im

theorem mem_upper : Complex.I ∈ upper := by simp [upper]

theorem simple_upper : IsSimplyConnected upper := by
  haveI : ContractibleSpace upper := (convex_halfSpace_im_gt 0).contractibleSpace ⟨_,mem_upper⟩
  exact inferInstanceAs (SimplyConnectedSpace upper)

theorem shift_upper {z : ℂ} (h : z ∈ upper) (x : ℝ) : z + (x : ℂ) ∈ upper := by simpa [upper] using h

noncomputable def param (p : ℂ) (r k : ℝ) (z : ℂ) :=
  p + (r : ℂ) * Complex.I * Complex.exp ((k : ℂ) * (z - Complex.I) * Complex.I)

noncomputable def stride (k : ℝ) := 2 * Real.pi / k

variable (p : ℂ) {r k R : ℝ}

theorem analytic (r k : ℝ) (z : ℂ) : AnalyticAt ℂ (param p r k) z := by
  unfold param
  exact analyticAt_const.add (analyticAt_const.mul (analyticAt_cexp.comp
    ((analyticAt_const.mul (analyticAt_id.sub analyticAt_const)).mul analyticAt_const)))

theorem param_circle (hk : k ≠ 0) (x : ℝ) :
    param p r k (Complex.I + ((x * stride k : ℝ) : ℂ)) = around p r x := by
  have he : k * (x * stride k) = 2 * Real.pi * x := by unfold stride; field_simp
  rw [param,around,add_sub_cancel_left,← Complex.ofReal_mul,he]

theorem param_stride (hk : k ≠ 0) (z : ℂ) : param p r k (z + (stride k : ℂ)) = param p r k z := by
  have he : k * stride k = 2 * Real.pi := by unfold stride; field_simp
  have hh : (k : ℂ) * (z + (stride k : ℂ) - Complex.I) * Complex.I =
      (k : ℂ) * (z - Complex.I) * Complex.I + 2 * (Real.pi : ℂ) * Complex.I := by
    have ht : (k : ℂ) * (stride k : ℂ) = 2 * (Real.pi : ℂ) := by exact_mod_cast he
    rw [← ht]
    ring
  rw [param,hh,Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one,param]

theorem param_norm (hr : 0 < r) (z : ℂ) :
    ‖param p r k z - p‖ = r * Real.exp (k * (1-z.im)) := by
  rw [param,add_sub_cancel_left,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hr,Complex.norm_I,mul_one,Complex.norm_exp]
  congr 2
  simp [Complex.mul_re,Complex.mul_im]
  ring

theorem finite_param (hr : 0 < r) (hr' : r < R) :
    ∃ k ≠ 0, MapsTo (param p r k) upper (finiteEnd p R) := by
  let k := Real.log (R/r)
  have hk : 0 < k := Real.log_pos ((one_lt_div hr).mpr hr')
  refine ⟨k,hk.ne',fun z hz => ?_⟩
  have he : Real.exp k = R/r := Real.exp_log (div_pos (hr.trans hr') hr)
  change 0 < ‖param p r k z - p‖ ∧ ‖param p r k z - p‖ < R
  rw [param_norm p hr]
  refine ⟨mul_pos hr (Real.exp_pos _),?_⟩
  have h := mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (show k * (1-z.im) < k by
    linarith only [mul_pos hk hz])) hr
  rwa [he,mul_div_cancel₀ _ hr.ne'] at h

theorem infinite_param (hR : 0 < R) (hr : R < r) :
    ∃ k ≠ 0, MapsTo (param 0 r k) upper (infinityEnd R) := by
  let k := Real.log (R/r)
  have hp := hR.trans hr
  have hk : k < 0 := Real.log_neg (div_pos hR hp) ((div_lt_one hp).mpr hr)
  refine ⟨k,hk.ne,fun z hz => ?_⟩
  have he : Real.exp k = R/r := Real.exp_log (div_pos hR hp)
  have hn := param_norm (k := k) 0 hp z
  rw [sub_zero] at hn
  change R < ‖param 0 r k z‖
  rw [hn]
  have h := mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (show k < k * (1-z.im) by
    linarith only [mul_neg_of_neg_of_pos hk hz])) hp
  rwa [he,mul_div_cancel₀ _ hp.ne'] at h

end ZilberPink.Energy.Hermitian.EndCover
