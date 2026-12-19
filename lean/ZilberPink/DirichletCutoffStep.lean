import ZilberPink.DirichletCutoffs
import ZilberPink.MotionCuspRadial

/-!
# A logarithmic step about a plane puncture
-/

namespace ZilberPink.Energy.Dirichlet

open Function Set Filter
open MeasureTheory
open scoped Topology ContDiff
noncomputable section

open Metric Cutoff
namespace LogCutoff

def step (a b : ℝ) (z : ℂ) := if z = 0 then 0 else profile a b (Real.log ‖z‖)

variable {a b : ℝ} (h : a < b) {z : ℂ}

theorem bounds (a b : ℝ) (z : ℂ) : step a b z ∈ Icc 0 1 := by
  unfold step
  split
  · exact ⟨le_rfl,zero_le_one⟩
  exact profile_mem _ _ _

theorem regular (a b : ℝ) (hz : z ≠ 0) :
    step a b =ᶠ[𝓝 z] profile a b ∘ Real.log ∘ norm :=
  (eventually_ne_nhds hz).mono fun _ hw => if_neg hw

include h

theorem inner (hz : ‖z‖ < Real.exp a) : step a b =ᶠ[𝓝 z] fun _ => 0 := by
  filter_upwards [(continuous_norm.tendsto z).eventually (eventually_lt_nhds hz)] with w hw
  by_cases he : w = 0
  · exact if_pos he
  rw [step,if_neg he]
  exact profile_zero h ((Real.log_le_iff_le_exp (norm_pos_iff.mpr he)).mpr hw.le)

theorem outer (hz : Real.exp b < ‖z‖) : step a b =ᶠ[𝓝 z] fun _ => 1 := by
  filter_upwards [(continuous_norm.tendsto z).eventually (eventually_gt_nhds hz)] with w hw
  have he := (Real.exp_pos _).trans hw
  rw [step,if_neg (norm_pos_iff.mp he)]
  exact profile_one h ((Real.le_log_iff_exp_le he).mpr hw.le)

theorem smooth : ContDiff ℝ ∞ (step a b) := by
  refine contDiff_iff_contDiffAt.mpr fun z => ?_
  by_cases hz : z = 0
  · exact contDiffAt_const.congr_of_eventuallyEq (inner h (by rw [hz,norm_zero]; exact Real.exp_pos _))
  exact ((smooth_profile a b).contDiffAt.comp z ((contDiffAt_norm ℝ hz).log (norm_ne_zero_iff.mpr hz))).congr_of_eventuallyEq
    (regular _ _ hz)

theorem derivative (hz : z ≠ 0) :
    ‖fderiv ℝ (step a b) z‖ = deriv (profile a b) (Real.log ‖z‖) / ‖z‖ := by
  have hd : DifferentiableAt ℝ norm z := (contDiffAt_norm ℝ hz).differentiableAt one_ne_zero
  have hl := (Real.hasDerivAt_log (norm_ne_zero_iff.mpr hz)).comp_hasFDerivAt z hd.hasFDerivAt
  have ht := ((smooth_profile a b).differentiable (by simp) (Real.log ‖z‖)).hasDerivAt.comp_hasFDerivAt z hl
  rw [(regular a b hz).fderiv_eq,ht.fderiv,norm_smul,norm_smul,norm_fderiv_norm hd,
    Real.norm_of_nonneg (deriv_profile_nn h _),Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),mul_one,div_eq_mul_inv]

omit h in
theorem exists_constant :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ a b : ℝ, a < b → ∀ t, deriv (profile a b) t ≤ D/(b-a) := by
  have hc := (smooth_profile 0 1).continuous_deriv (by simp)
  obtain ⟨C,hC⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ) 1)).bddAbove_image hc.continuousOn
  have hh (t : ℝ) : deriv (profile 0 1) t ≤ max 0 C := by
    by_cases h : t ∈ Icc 0 1
    · exact (hC ⟨t,h,rfl⟩).trans (le_max_right _ _)
    rw [deriv_profile_zero zero_lt_one h]
    exact le_max_left _ _
  refine ⟨max 0 C,le_max_left _ _,fun a b hab t => ?_⟩
  have he : profile a b = profile 0 1 ∘ fun y => (y-a)/(b-a) := by funext y; simp [profile]
  have hd := ((smooth_profile 0 1).differentiable (by simp) ((t-a)/(b-a))).hasDerivAt.comp t
    (((hasDerivAt_id' t).sub_const a).div_const (b-a))
  rw [he,hd.deriv,mul_one_div]
  exact div_le_div_of_nonneg_right (hh _) (sub_nonneg.mpr hab.le)

end LogCutoff

end
end ZilberPink.Energy.Dirichlet
