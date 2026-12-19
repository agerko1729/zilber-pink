import ZilberPink.ExtensionGeometryMass

/-!
# Transversality from a generic open

The derivatives of an adapted analytic frame obey the
horizontal equations everywhere if they obey them generically.
-/

namespace ZilberPink.Coordinates.HorizontalExtension

open PuncturedLine Set Filter ComplexGerms Matrix
open scoped Topology Matrix.Norms.Elementwise

variable {r d : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H F : Vec d → Mat r} {x : Vec d}

theorem horizontal_of_generic (h : ∀ᶠ y in generic (0 : Vec d), MarkedAt w a Q H y)
    (ha : AnalyticAt ℂ F 0) (hf : ∀ᶠ y in 𝓝 0, (F y).det ≠ 0 ∧ ∀ p, step a (F y) p = step a (H y) p) :
    HorizontalFrame a H F := by
  have hg (i j) : AnalyticAt ℂ (fun t => F t i j) 0 := analyticAt_pi_iff.mp (analyticAt_pi_iff.mp ha i) j
  have hn := hf.self_of_nhds.1
  have hs : ∀ᶠ y in generic (0 : Vec d), HorizontalFrame a (fun t => H (y+t)) (fun t => F (y+t)) := by
    filter_upwards [h,ha.eventually_analyticAt.filter_mono generic_le_nhds,
      hf.eventually_nhds.filter_mono generic_le_nhds] with y hy ha hf
    obtain ⟨B,hB⟩ := hy.2
    have he : AnalyticAt ℂ (fun t => y+t) 0 := analyticAt_const.fun_add analyticAt_id
    have ht : Tendsto (fun t => y+t) (𝓝 0) (𝓝 y) := by simpa only [add_zero] using he.continuousAt.tendsto
    exact hB.change_frame (fun i j => analyticAt_pi_iff.mp (analyticAt_pi_iff.mp (ha.comp_of_eq he (add_zero y)) i) j)
      (ht.eventually hf)
  refine ⟨hg,hf,fun v j => ?_⟩
  apply (mem_step_iff a (F 0) (isUnit_iff_ne_zero.mpr hn) _ _).mpr
  intro i hi
  let u := fun t => ∑ k, (F t)⁻¹ i k * fderiv ℂ (fun s => F s k j) t v
  have hc : ContinuousAt u 0 := tendsto_finsetSum _ fun k _ =>
    (analytic_inverse_frame hg hn i k).continuousAt.mul ((hg k j).fderiv.continuousAt.clm_apply continuousAt_const)
  have he : ∀ᶠ y in generic (0 : Vec d), u y = 0 := by
    filter_upwards [hs] with y hy
    have hh := (mem_step_iff a _ (isUnit_iff_ne_zero.mpr hy.flags.self_of_nhds.1) _ _).mp (hy.horizontal v j) i hi
    change ∑ k, (F (y + 0))⁻¹ i k * fderiv ℂ (fun s => F (y+s) k j) 0 v = 0 at hh
    have hs (k : Fin r) : fderiv ℂ (fun s => F (y+s) k j) 0 = fderiv ℂ (fun s => F s k j) y := by
      rw [fderiv_comp_add_left (f := fun s => F s k j),add_zero]
    simpa only [add_zero,hs] using hh
  exact isClosed_singleton.mem_of_tendsto (hc.tendsto.mono_left generic_le_nhds) he

theorem analyticAt_of_generic {f : Vec d → ℂ} (hf : ∀ᶠ y in generic x, AnalyticAt ℂ f y)
    (hc : ∀ᶠ y in 𝓝 x, ContinuousAt f y) : AnalyticAt ℂ f x := by
  obtain ⟨g,hg,he⟩ := removable hf ⟨‖f x‖ + 1,
    (hc.self_of_nhds.norm.eventually_lt continuousAt_const (lt_add_one _)).mono fun _ h => h.le⟩
  apply hg.congr
  filter_upwards [hc,hg.eventually_analyticAt,eventually_generic_near he] with y hc ha he
  exact tendsto_nhds_unique (ha.continuousAt.tendsto.mono_left generic_le_nhds)
    ((hc.tendsto.mono_left generic_le_nhds).congr' he)

end ZilberPink.Coordinates.HorizontalExtension
