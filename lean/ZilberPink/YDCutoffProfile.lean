import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# A smooth transition between two real thresholds

The derivative has bounded size after rescaling. When the
thresholds are positive, its integral on the positive axis
is exactly one.
-/

namespace ZilberPink.Energy.Cutoff

open Filter Set MeasureTheory
open scoped Topology ContDiff

noncomputable section

def profile (a b x : ℝ) : ℝ := Real.smoothTransition ((x-a)/(b-a))

variable {a b x : ℝ}

theorem smooth_profile (a b : ℝ) : ContDiff ℝ ∞ (profile a b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

theorem profile_mem (a b x : ℝ) : profile a b x ∈ Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem profile_zero (h : a < b) (hx : x ≤ a) : profile a b x = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_nonneg.mpr h.le))

theorem profile_one (h : a < b) (hx : b ≤ x) : profile a b x = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.mpr h)).mpr (sub_le_sub_right hx a))

theorem monotone_profile (h : a < b) : Monotone (profile a b) := fun _ _ hx =>
  Real.smoothTransition.monotone (div_le_div_of_nonneg_right (sub_le_sub_right hx a) (sub_nonneg.mpr h.le))

theorem deriv_profile_nn (h : a < b) (x : ℝ) : 0 ≤ deriv (profile a b) x :=
  (monotone_profile h).deriv_nonneg

theorem deriv_profile_zero (h : a < b) (hx : x ∉ Icc a b) : deriv (profile a b) x = 0 := by
  rcases lt_or_ge x a with ha | ha
  · have he : profile a b =ᶠ[𝓝 x] fun _ => 0 :=
      (eventually_lt_nhds ha).mono fun _ hy => profile_zero h hy.le
    rw [he.deriv_eq,deriv_const]
  · have hb : b < x := lt_of_not_ge fun hh => hx ⟨ha,hh⟩
    have he : profile a b =ᶠ[𝓝 x] fun _ => 1 :=
      (eventually_gt_nhds hb).mono fun _ hy => profile_one h hy.le
    rw [he.deriv_eq,deriv_const]

theorem total_deriv_profile (ha : 0 < a) (h : a < b) :
    IntegrableOn (deriv (profile a b)) (Ioi 0) ∧ (∫ x in Ioi 0, deriv (profile a b) x) = 1 := by
  have he : profile a b =ᶠ[atTop] fun _ => 1 := (eventually_ge_atTop b).mono fun _ hx => profile_one h hx
  have hg : Tendsto (profile a b) atTop (𝓝 1) := tendsto_const_nhds.congr' he.symm
  have hd (x : ℝ) (_ : x ∈ Ici 0) : HasDerivAt (profile a b) (deriv (profile a b) x) x :=
    ((smooth_profile a b).differentiable (by simp) x).hasDerivAt
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd (fun x _ => deriv_profile_nn h x) hg,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun x _ => deriv_profile_nn h x) hg,
    profile_zero h ha.le,sub_zero]

theorem bounded_deriv_profile :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b, a < b → ∀ x, deriv (profile a b) x ≤ C/(b-a) := by
  have hc := (smooth_profile 0 1).continuous_deriv (by simp)
  obtain ⟨y,hy,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (show (0:ℝ) ≤ 1 by norm_num))
    hc.continuousOn
  have hn := deriv_profile_nn zero_lt_one y
  refine ⟨deriv (profile 0 1) y,hn,fun a b h x => ?_⟩
  let r := (x-a)/(b-a)
  have hr : deriv (profile 0 1) r ≤ deriv (profile 0 1) y := by
    by_cases hu : r ∈ Icc 0 1
    · exact hm hu
    · rw [deriv_profile_zero zero_lt_one hu]; exact hn
  have he : profile a b = profile 0 1 ∘ (fun x => (x-a)/(b-a)) := by
    ext t
    simp only [profile,Function.comp_apply,sub_zero,div_one]
  have hd := (((smooth_profile 0 1).differentiable (by simp) r).hasDerivAt).comp x
    (((hasDerivAt_id' x).sub_const a).div_const (b-a))
  rw [he,hd.deriv,one_div,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right hr (sub_nonneg.mpr h.le)

end
end ZilberPink.Energy.Cutoff
