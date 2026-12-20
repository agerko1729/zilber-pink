import ZilberPink.NBGerm
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Subpower growth of a nonnegative function at deleted points

The inverted disk comparison of NBMaximum extends to
functions whose every fixed positive power vanishes
after multiplication by a local boundary coordinate.
-/

namespace ZilberPink.Coordinates.HiggsGerm

open Set Metric Filter PuncturedLine
open scoped Topology
noncomputable section

variable {u : ℂ → ℝ} {D : Finset ℂ}

structure Subpower (D : Finset ℂ) (u : ℂ → ℝ) : Prop where
  finite : ∀ p ∈ D, ∀ n : ℕ, ContinuousAt (fun z => ‖z-p‖ * (u z)^n) p
  infinity : ∀ n : ℕ, ContinuousAt (fun z => ‖z‖ * (u z⁻¹)^n) 0

noncomputable def factor (D : Finset ℂ) (a w : ℂ) : ℂ :=
  w * ∏ p ∈ D, (a * w + 1 - p * w)

theorem analytic_factor (D : Finset ℂ) (a w : ℂ) : AnalyticAt ℂ (factor D a) w := by
  apply analyticAt_id.fun_mul
  exact Finset.analyticAt_fun_prod _ fun _ _ =>
    ((analyticAt_const.fun_mul analyticAt_id).add analyticAt_const).sub (analyticAt_const.fun_mul analyticAt_id)

theorem factor_ne (D : Finset ℂ) (a w : ℂ) :
    factor D a w ≠ 0 ↔ w ≠ 0 ∧ a + w⁻¹ ∉ D := by
  by_cases h : w = 0
  · simp [factor, h]
  have he (p : ℂ) : a * w + 1 - p * w = (a + w⁻¹ - p) * w := by
    rw [sub_mul, add_mul, inv_mul_cancel₀ h]
  simp only [factor, mul_ne_zero_iff, Finset.prod_ne_zero_iff, he, sub_ne_zero]
  exact ⟨fun ⟨_, h'⟩ => ⟨h, fun hp => (h' _ hp).1 rfl⟩,
    fun ⟨_, h'⟩ => ⟨h, fun p hp => ⟨fun he => h' (he.symm ▸ hp), h⟩⟩⟩

theorem Subpower.continuous (hs : Subpower D u) (hc : ∀ x ∉ D, ContinuousAt u x) (a : ℂ) (n : ℕ) :
    Continuous (fun w : ℂ => u (a+w⁻¹)^n * ‖factor D a w‖) := by
  classical
  apply continuous_iff_continuousAt.mpr
  intro w
  by_cases hw : w = 0
  · subst w
    let f := fun t : ℂ => t / (a*t+1)
    let g := fun t : ℂ => (a*t+1) * ∏ p ∈ D, (a*t+1-p*t)
    have hA : Continuous (fun t : ℂ => a*t+1) := by fun_prop
    have hn : a*(0:ℂ)+1 ≠ 0 := by simp
    have hf : ContinuousAt f 0 := continuousAt_id.div hA.continuousAt hn
    have hg : Continuous g := by unfold g; fun_prop
    have h := ((hs.infinity n).comp_of_eq hf (by simp [f])).mul hg.continuousAt.norm
    apply h.congr_of_eventuallyEq
    filter_upwards [hA.continuousAt.eventually_ne hn] with t ht
    change u (a+t⁻¹)^n * ‖factor D a t‖ = (‖f t‖ * u (f t)⁻¹^n) * ‖g t‖
    by_cases hz : t = 0
    · simp [hz,f,factor]
    have he : f t * g t = factor D a t := by unfold f g factor; rw [← mul_assoc,div_mul_cancel₀ _ ht]
    have hk : (f t)⁻¹ = a+t⁻¹ := by unfold f; rw [inv_div,add_div,mul_div_cancel_right₀ _ hz,one_div]
    rw [hk,← he,norm_mul]
    ring
  let f := fun t : ℂ => a+t⁻¹
  have hf : ContinuousAt f w := continuousAt_const.add (continuousAt_inv₀ hw)
  by_cases hp : f w ∈ D
  · let g := fun t : ℂ => factor (D.erase (f w)) a t * t
    have hg : ContinuousAt g w := (analytic_factor _ _ _).continuousAt.mul continuousAt_id
    have h := ((hs.finite _ hp n).comp hf).mul hg.norm
    apply h.congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds hw] with t ht
    change u (f t)^n * ‖factor D a t‖ = (‖f t - f w‖ * u (f t)^n) * ‖g t‖
    have he : g t * (f t - f w) = factor D a t := by
      have hu : t * (f t - f w) = a*t+1-(f w)*t := by
        rw [show f t = _ from rfl,mul_sub,mul_add,mul_inv_cancel₀ ht]; ring
      unfold g factor
      rw [mul_assoc,hu,mul_assoc,Finset.prod_erase_mul _ _ hp]
    rw [← he,norm_mul]
    ring
  exact (((hc _ hp).comp hf).pow n).mul (analytic_factor D a w).continuousAt.norm

end
end ZilberPink.Coordinates.HiggsGerm
