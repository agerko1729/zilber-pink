import ZilberPink.BoundaryPositivityGaugeFamily
import Mathlib.Analysis.Complex.RemovableSingularity

/-! Jointly holomorphic division by the first coordinate. -/

namespace ZilberPink.Fuchsian.BoundaryFamily

open Matrix Filter Set Coordinates BoundaryPositivity
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {s : E}

private theorem scalar_slope {F : ℂ × E → ℂ} (h : AnalyticAt ℂ F (0,s)) :
    ∃ G : ℂ × E → ℂ, AnalyticAt ℂ G (0,s) ∧ ∀ᶠ t in 𝓝 ((0:ℂ),s), F t = F (0,t.2) + t.1 * G t := by
  let f := fun t : ℂ × E => t.1⁻¹ * (F t - F (0,t.2))
  have ha : ∀ᶠ t in 𝓝 ((0:ℂ),s), t.1 ≠ 0 → AnalyticAt ℂ f t := by
    have hh : AnalyticAt ℂ (fun t : ℂ × E => F (0,t.2)) (0,s) :=
      h.comp_of_eq (analyticAt_const.prod analyticAt_snd) rfl
    filter_upwards [h.eventually_analyticAt,hh.eventually_analyticAt] with t ht hh hn
    exact (analyticAt_fst.inv hn).fun_mul (ht.sub hh)
  have hf : ∀ᶠ y in 𝓝 s, ∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧ H =ᶠ[𝓝[≠] 0] (fun z => f (z,y)) := by
    have ht : Tendsto (fun y => ((0:ℂ),y)) (𝓝 s) (𝓝 (0,s)) := tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [ht.eventually h.eventually_analyticAt] with y hy
    let b := fun z => F (z,y)
    have hb : AnalyticAt ℂ b 0 := hy.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
    have hu : {z | AnalyticAt ℂ b z} ∈ 𝓝 0 := hb.eventually_analyticAt
    refine ⟨dslope b 0,((Complex.differentiableOn_dslope hu).mpr (fun _ h => h.differentiableAt.differentiableWithinAt)).analyticAt hu,?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    have he := sub_smul_dslope b 0 z
    rw [sub_zero,smul_eq_mul] at he
    change dslope b 0 z = z⁻¹ * (b z - b 0)
    rw [←he,inv_mul_cancel_left₀ (show z ≠ 0 from hz)]
  obtain ⟨G,hG,hg⟩ := removable_family ha hf
  refine ⟨G,hG,?_⟩
  filter_upwards [hg] with ⟨z,y⟩ hg
  by_cases hn : z = 0
  · simp [hn]
  rw [hg hn,show f (z,y) = _ from rfl,mul_inv_cancel_left₀ hn]
  abel

theorem matrix_slope {r : ℕ} {F : ℂ × E → Mat r} (h : AnalyticAt ℂ F (0,s)) :
    ∃ G : ℂ × E → Mat r, AnalyticAt ℂ G (0,s) ∧ ∀ᶠ t in 𝓝 ((0:ℂ),s), F t = F (0,t.2) + t.1 • G t := by
  choose g hg he using fun i j => scalar_slope (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp h i) j)
  refine ⟨fun t i j => g i j t,analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr (hg i),?_⟩
  filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (he i))] with t ht
  exact Matrix.ext (fun i j => ht i j)

end
end ZilberPink.Fuchsian.BoundaryFamily
