import ZilberPink.CMRemainder
import ZilberPink.CMDominantGrowth

/-!
# Uniform control of the invariant on the fundamental domain
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

namespace Delta

open CM

open UpperHalfPlane ModularGroup
variable (v : ℂ)

theorem estimate_cusp :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ z in cusp, |‖J z + v‖ - Real.exp (2*Real.pi*z.im)| ≤ C := by
  obtain ⟨c,hc⟩ := remainder_limit
  refine ⟨‖c+v‖+1,by positivity,?_⟩
  have ht := (hc.add_const v).norm.eventually (gt_mem_nhds (lt_add_one ‖c+v‖))
  filter_upwards [ht] with z hz
  rw [← mainPart_norm]
  apply (abs_norm_sub_norm_le _ _).trans
  rw [show J z + v - mainPart z = J z - mainPart z + v by ring]
  exact hz.le

/-- The second bound is needed only eventually in the index. -/
theorem estimate_domain :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ z : ℍ, z ∈ fd → ‖J z + v‖ ≤ Real.exp (2*Real.pi*z.im) + C) ∧
      ∀ᶠ m : ℕ in atTop, |‖J (CM.principal m) + v‖ - Real.exp (Real.pi*Real.sqrt m)| ≤ C := by
  obtain ⟨C,hC,h⟩ := estimate_cusp v
  have hu : Tendsto (fun z : ℍ => (z : ℂ)) atImInfty cusp := tendsto_comap_iff.mpr tendsto_comap
  obtain ⟨Y,hY⟩ := (atImInfty_mem _).mp (hu.eventually h)
  have hf : Continuous (fun z : ℍ => ‖J z + v‖) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact (((modular_J.analytic _ z.im_pos).continuousAt.comp
      (show ContinuousAt (fun z : ℍ => (z : ℂ)) z by fun_prop)).add continuousAt_const).norm
  obtain ⟨D,hD⟩ := (isCompact_truncatedFundamentalDomain Y).bddAbove_image hf.continuousOn
  refine ⟨max C D,hC.trans (le_max_left ..),fun z hz => ?_,?_⟩
  · rcases le_total Y z.im with hh | hh
    · have h₁ : |‖J z + v‖ - Real.exp (2*Real.pi*z.im)| ≤ C := hY z hh
      linarith only [(abs_le.mp h₁).2,le_max_left C D]
    have h₂ : ‖J z + v‖ ≤ D := hD ⟨z,⟨hz,hh⟩,rfl⟩
    linarith only [h₂,le_max_right C D,Real.exp_pos (2*Real.pi*z.im)]
  filter_upwards [tendsto_principal_cusp.eventually h] with m hm
  have he : 2*Real.pi*(CM.principal m).im = Real.pi * Real.sqrt m := by simp [CM.principal]; ring
  rw [he] at hm
  exact hm.trans (le_max_left ..)

end Delta
end
end ZilberPink.Legendre
