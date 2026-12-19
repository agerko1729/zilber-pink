import ZilberPink.YDCutoffProfile
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# A local cusp cutoff estimate

In a conformal coordinate of metric density ρ, the integral
of the gradient norm against area has Euclidean density
ρ times the norm of the real derivative. On the transition
annulus the hypothesis is ρ(z) ≤ 1/(T ‖z‖).
-/

namespace ZilberPink.Energy.Cutoff

open Filter Set MeasureTheory Metric
open scoped Topology ContDiff

noncomputable section

def radial (a b : ℝ) (z : ℂ) : ℝ := profile a b ‖z‖

variable {a b T : ℝ}

private theorem zero_near_origin (ha : 0 < a) (h : a < b) :
    radial a b =ᶠ[𝓝 0] fun _ => 0 := by
  filter_upwards [ball_mem_nhds (0:ℂ) ha] with z hz
  exact profile_zero h (mem_ball_zero_iff.mp hz).le

theorem smooth_radial (ha : 0 < a) (h : a < b) : ContDiff ℝ ∞ (radial a b) := by
  refine contDiff_iff_contDiffAt.mpr fun z => ?_
  by_cases hz : z = 0
  · subst z
    exact contDiffAt_const.congr_of_eventuallyEq (zero_near_origin ha h)
  · exact (smooth_profile a b).contDiffAt.comp z (contDiffAt_norm ℝ hz)

theorem norm_radial (ha : 0 < a) (h : a < b) (z : ℂ) :
    ‖fderiv ℝ (radial a b) z‖ = deriv (profile a b) ‖z‖ := by
  by_cases hz : z = 0
  · subst z
    rw [(zero_near_origin ha h).fderiv_eq, fderiv_const_apply, norm_zero,norm_zero,
      deriv_profile_zero h (fun hx => ha.not_ge hx.1)]
  · have hd : DifferentiableAt ℝ norm z := (contDiffAt_norm ℝ hz).differentiableAt one_ne_zero
    have he := (((smooth_profile a b).differentiable (by simp) ‖z‖).hasDerivAt.comp_hasFDerivAt z hd.hasFDerivAt).fderiv
    change ‖fderiv ℝ (profile a b ∘ norm) z‖ = _
    rw [he,norm_smul,Real.norm_of_nonneg (deriv_profile_nn h _),norm_fderiv_norm hd,mul_one]

private theorem radial_mass (ha : 0 < a) (h : a < b) :
    Integrable (fun z : ℂ => deriv (profile a b) ‖z‖ / ‖z‖) ∧
      (∫ z : ℂ, deriv (profile a b) ‖z‖ / ‖z‖) = 2 * Real.pi := by
  let f := fun r : ℝ => deriv (profile a b) r / r
  have he : EqOn (fun y : ℝ => y ^ (Module.finrank ℝ ℂ - 1) • f y) (deriv (profile a b)) (Ioi 0) := by
    intro x hx
    have hn : x ≠ 0 := (show 0 < x from hx).ne'
    simp only [Complex.finrank_real_complex, Nat.reduceSub,pow_one,smul_eq_mul,f]
    field_simp
  obtain ⟨hi, hv⟩ := total_deriv_profile ha h
  refine ⟨(integrable_fun_norm_addHaar (volume : Measure ℂ) (f := f)).mpr ?_,?_⟩
  · exact hi.congr_fun he.symm measurableSet_Ioi
  · rw [integral_fun_norm_addHaar (volume : Measure ℂ) f,setIntegral_congr_fun measurableSet_Ioi he,hv]
    simp [Complex.finrank_real_complex,Measure.real,Complex.volume_ball,nsmul_eq_mul]

theorem radial_integral_le (ha : 0 < a) (h : a < b)
    {ρ : ℂ → ℝ} (hm : Measurable ρ) (hn : ∀ z, 0 ≤ ρ z)
    (hb : ∀ z, ‖z‖ ∈ Icc a b → ρ z ≤ 1/(T * ‖z‖)) :
    Integrable (fun z => ρ z * ‖fderiv ℝ (radial a b) z‖) ∧
      (∫ z, ρ z * ‖fderiv ℝ (radial a b) z‖) ≤ 2 * Real.pi / T := by
  have hnn (z : ℂ) : 0 ≤ ρ z * ‖fderiv ℝ (radial a b) z‖ := mul_nonneg (hn z) (norm_nonneg _)
  obtain ⟨hi,he⟩ := radial_mass ha h
  have hle (z : ℂ) : ρ z * ‖fderiv ℝ (radial a b) z‖ ≤ deriv (profile a b) ‖z‖ / ‖z‖ / T := by
    rw [norm_radial ha h z]
    by_cases hz : ‖z‖ ∈ Icc a b
    · exact (mul_le_mul_of_nonneg_right (hb z hz) (deriv_profile_nn h _)).trans_eq (by ring)
    · rw [deriv_profile_zero h hz,mul_zero,zero_div,zero_div]
  have hmeas : Measurable (fun z => ρ z * ‖fderiv ℝ (radial a b) z‖) :=
    hm.mul ((smooth_radial ha h).continuous_fderiv (by simp)).norm.measurable
  have hg : Integrable (fun z => ρ z * ‖fderiv ℝ (radial a b) z‖) :=
    (hi.div_const T).mono' hmeas.aestronglyMeasurable
      (.of_forall fun z => by rw [Real.norm_of_nonneg (hnn z)]; exact hle z)
  refine ⟨hg, (integral_mono hg (hi.div_const T) hle).trans_eq ?_⟩
  rw [integral_div,he]

/-- A smooth cutoff at depths T and 2T in the punctured disk.
The metric bound is the local cusp estimate from Schwarz--Pick. -/
theorem exists_cusp {R T : ℝ} (hR : 0 < R) (hT : 0 < T) {ρ : ℂ → ℝ}
    (hm : Measurable ρ) (hn : ∀ z, 0 ≤ ρ z)
    (hu : ∀ z, 0 < ‖z‖ → ‖z‖ < R → ρ z ≤ 1 / (Real.log (R / ‖z‖) * ‖z‖)) :
    ∃ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ z, ψ z ∈ Icc 0 1) ∧
      (∀ z, ‖z‖ ≤ R * Real.exp (-(2*T)) → ψ z = 0) ∧
      (∀ z, R * Real.exp (-T) ≤ ‖z‖ → ψ z = 1) ∧
      Integrable (fun z => ρ z * ‖fderiv ℝ ψ z‖) ∧
      (∫ z, ρ z * ‖fderiv ℝ ψ z‖) ≤ 2 * Real.pi / T := by
  let a := R * Real.exp (-(2*T))
  let b := R * Real.exp (-T)
  have ha : 0 < a := by unfold a; positivity
  have h : a < b := mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) hR
  refine ⟨radial a b,smooth_radial ha h,fun z => profile_mem _ _ _,
    fun z hz => profile_zero h hz,fun z hz => profile_one h hz,radial_integral_le ha h hm hn ?_⟩
  intro z hz
  have hp := ha.trans_le hz.1
  have hb : b < R := mul_lt_of_lt_one_right hR (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hT))
  have hl : T ≤ Real.log (R/‖z‖) := by
    have hh := Real.log_le_log hp hz.2
    rw [show b = R * Real.exp (-T) from rfl, Real.log_mul hR.ne' (Real.exp_ne_zero _),Real.log_exp] at hh
    rw [Real.log_div hR.ne' hp.ne']
    linarith
  exact (hu z hp (hz.2.trans_lt hb)).trans (one_div_le_one_div_of_le (mul_pos hT hp)
    (mul_le_mul_of_nonneg_right hl hp.le))

end
end ZilberPink.Energy.Cutoff
