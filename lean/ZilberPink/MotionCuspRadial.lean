import ZilberPink.ZCRadial
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Plane area in logarithmic radial coordinates

The factor of reciprocal radius squared turns the
radial integral into a constant multiple of Lebesgue
integration on the real line.
-/

namespace ZilberPink.Energy.Cutoff

open MeasureTheory Set

noncomputable section

def logRadial (m : ℝ → ℝ) (z : ℂ) : ℝ := m (Real.log ‖z‖) / ‖z‖^2

theorem logRadial_integral {m : ℝ → ℝ} (hm : Integrable m) :
    Integrable (logRadial m) ∧ (∫ z, logRadial m z) = 2 * Real.pi * ∫ t, m t := by
  let f := fun r : ℝ => m (Real.log r) / r^2
  have hd : ∀ x ∈ Ioi (0 : ℝ), HasDerivWithinAt Real.log x⁻¹ (Ioi 0) x :=
    fun x hx => (Real.hasDerivAt_log (ne_of_gt hx)).hasDerivWithinAt
  have hi := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd
    Real.strictMonoOn_log.injOn m).mp hm.integrableOn
  have he : EqOn (fun y : ℝ => y ^ (Module.finrank ℝ ℂ - 1) • f y)
      (fun y : ℝ => |y⁻¹| • m (Real.log y)) (Ioi 0) := by
    intro x hx
    have hn : 0 < x := hx
    simp only [Complex.finrank_real_complex,Nat.reduceSub,pow_one,smul_eq_mul,f,abs_of_pos (inv_pos.mpr hn)]
    field_simp
  have hs : Real.log '' Ioi 0 = univ := eq_univ_of_forall fun t => ⟨Real.exp t,Real.exp_pos t,Real.log_exp t⟩
  refine ⟨(integrable_fun_norm_addHaar (volume : Measure ℂ) (f := f)).mpr
    (hi.congr_fun he.symm measurableSet_Ioi),?_⟩
  change (∫ z : ℂ, f ‖z‖) = _
  rw [integral_fun_norm_addHaar (volume : Measure ℂ) f,setIntegral_congr_fun measurableSet_Ioi he,
    ← integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd Real.strictMonoOn_log.injOn m,
    hs,setIntegral_univ]
  simp [Complex.finrank_real_complex,Measure.real,Complex.volume_ball,nsmul_eq_mul,mul_assoc]

def logTail (a t : ℝ) := 5 * (1 + (t - a)^2)⁻¹

theorem logTail_nonneg (a t : ℝ) : 0 ≤ logTail a t := by unfold logTail; positivity

theorem logTail_integral (a : ℝ) : Integrable (logTail a) ∧ (∫ t, logTail a t) = 5 * Real.pi := by
  refine ⟨(integrable_inv_one_add_sq.comp_sub_right a).const_mul _,?_⟩
  unfold logTail
  rw [integral_const_mul,integral_sub_right_eq_self (fun t : ℝ => (1+t^2)⁻¹) a,integral_univ_inv_one_add_sq]

def logPlateau (a b : ℝ) : ℝ → ℝ := (Icc a b).indicator (fun _ => 1)

theorem logPlateau_nonneg (a b t : ℝ) : 0 ≤ logPlateau a b t := by
  exact indicator_nonneg (fun _ _ => zero_le_one) t

theorem logPlateau_integral {a b : ℝ} (h : a ≤ b) :
    Integrable (logPlateau a b) ∧ (∫ t, logPlateau a b t) = b - a := by
  refine ⟨(continuousOn_const.integrableOn_compact isCompact_Icc).integrable_indicator measurableSet_Icc,?_⟩
  simp [logPlateau,integral_indicator measurableSet_Icc,Measure.real,Real.volume_Icc,sub_nonneg.mpr h]

end
end ZilberPink.Energy.Cutoff
