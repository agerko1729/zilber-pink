import ZilberPink.CuspGeneralPair
import ZilberPink.RealCMImaginary
import ZilberPink.CMDominantGap

/-!
# Separation from every nonzero algebraic slope at a principal modulus
-/

namespace ZilberPink.Legendre.RealCM

open Function Set Filter
open scoped Topology
noncomputable section

open CM Delta CuspBalance CuspGeneral RatioLog
variable {α : ℂ}

theorem dominant_size :
    ∀ᶠ n : ℕ in atTop, ∀ y ∈ exceptional, discIndex y ≤ n → ‖jInvariant y‖ ≤ ‖modulus n‖ := by
  filter_upwards [principal_norm_gap 768,eventually_gt_atTop 0] with n hn hp y hy hY
  have hj := J_patch _ (Patch.covers hy.1 hy.2.1)
  have hz := primitivePoints_subset _ (mem_discIndex hy).2
  by_cases h : jInvariant y = modulus n
  · rw [h]
  have ht := hn _ hY _ hz (fun he => h (hj.symm.trans (congrArg (fun v => v+768) he)))
  rw [hj] at ht
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right ((norm_nonneg _).trans ht) (by positivity))

theorem slope_gap (hα : α ≠ 0) (ha : IsAlgebraic ℚ α) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ y ∈ exceptional, discIndex y ≤ n →
      jInvariant y ≠ modulus n →
      ‖modulus n‖ ≤ C * rate n * ‖modulus n - α * jInvariant y‖ := by
  have hh (n : ℕ) (y : ℂ) : |‖modulus n‖ - ‖α‖*‖jInvariant y‖| ≤ ‖modulus n - α*jInvariant y‖ := by
    rw [←norm_mul]
    exact abs_norm_sub_norm_le _ _
  by_cases he : ‖α‖ = 1
  · refine ⟨6,by norm_num,?_⟩
    filter_upwards [principal_norm_gap 768] with n hn y hy hY hne
    have hj := J_patch _ (Patch.covers hy.1 hy.2.1)
    have hz := primitivePoints_subset _ (mem_discIndex hy).2
    have ht := hn _ hY _ hz (fun e => hne (hj.symm.trans (congrArg (fun v => v+768) e)))
    rw [hj] at ht
    have hk := hh n y
    rw [he,one_mul] at hk
    refine (ht.trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hk) (by positivity))).trans ?_
    gcongr
    exact le_rate n
  obtain ⟨C,hC,h⟩ := principal_gap (d:=1) (e:=1) (by decide) (by decide) (norm_pos_iff.mpr hα) he (algebraic_norm ha)
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with n hn y hy hY _
  have ht := hn _ hY _ (primitivePoints_subset _ (mem_discIndex hy).2)
  simp only [J_patch _ (Patch.covers hy.1 hy.2.1),pow_one] at ht
  exact ((le_max_left _ _).trans ht).trans (mul_le_mul_of_nonneg_left (hh _ _) (mul_nonneg hC.le (rate_pos _).le))
end
end ZilberPink.Legendre.RealCM
