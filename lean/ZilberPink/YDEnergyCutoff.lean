import ZilberPink.YDCutoffProfile
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A smooth cutoff of log energy

The derivative bound is independent of the energy threshold.
-/

namespace ZilberPink.Energy.Cutoff

open Set
open scoped ContDiff

noncomputable section

def energy (A x : ℝ) : ℝ := 1 - profile (Real.log A - Real.log 2) (Real.log A) x

variable {A e : ℝ}

private theorem lt_log (A : ℝ) : Real.log A - Real.log 2 < Real.log A :=
  sub_lt_self _ (Real.log_pos (by norm_num))

theorem smooth_energy (A : ℝ) : ContDiff ℝ ∞ (energy A) := contDiff_const.sub (smooth_profile _ _)

theorem energy_mem (A x : ℝ) : energy A x ∈ Icc 0 1 := by
  obtain ⟨hl,hu⟩ := profile_mem (Real.log A - Real.log 2) (Real.log A) x
  exact ⟨sub_nonneg.mpr hu,sub_le_self _ hl⟩

theorem energy_one (he : 0 < e) (h : e ≤ A/2) : energy A (Real.log e) = 1 := by
  have ha : 0 < A := by linarith
  have hl := Real.log_le_log he h
  rw [Real.log_div ha.ne' (by norm_num)] at hl
  rw [energy,profile_zero (lt_log A) hl,sub_zero]

theorem energy_zero (ha : 0 < A) (h : A ≤ e) : energy A (Real.log e) = 0 := by
  rw [energy,profile_one (lt_log A) (Real.log_le_log ha h),sub_self]

private theorem deriv_energy (A x : ℝ) :
    deriv (energy A) x = - deriv (profile (Real.log A - Real.log 2) (Real.log A)) x :=
  (((smooth_profile _ _).differentiable (by simp) x).hasDerivAt.const_sub 1).deriv

theorem energy_transition (ha : 0 < A) (he : 0 < e) (h : deriv (energy A) (Real.log e) ≠ 0) :
    e ∈ Icc (A/2) A := by
  have hb : Real.log e ∈ Icc (Real.log A - Real.log 2) (Real.log A) := by
    by_contra hm
    exact h (by rw [deriv_energy,deriv_profile_zero (lt_log A) hm,neg_zero])
  rw [← Real.log_div ha.ne' (by norm_num : (2:ℝ) ≠ 0)] at hb
  exact ⟨(Real.log_le_log_iff (half_pos ha) he).mp hb.1,(Real.log_le_log_iff he ha).mp hb.2⟩

theorem bounded_deriv_energy : ∃ L : ℝ, 0 ≤ L ∧ ∀ A x, |deriv (energy A) x| ≤ L := by
  obtain ⟨C,hC,h⟩ := bounded_deriv_profile
  refine ⟨C / Real.log 2, div_nonneg hC (Real.log_pos (by norm_num)).le,fun A x => ?_⟩
  rw [deriv_energy,abs_neg,abs_of_nonneg (deriv_profile_nn (lt_log A) x)]
  simpa only [sub_sub_cancel] using h _ _ (lt_log A) x

end
end ZilberPink.Energy.Cutoff
