import ZilberPink.FlagCoordinates
import ZilberPink.FlatFlag

/-!
# The rank of a plot in normalized flag coordinates

Recenter the plot in the original marking. The derivative
rank of the lowering gauge at each sufficiently nearby point
is the flag rank of a horizontal frame at that point.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter LowerGauge Module
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {Z : Subvariety X} {i : X} {g : Vec d → X}

theorem exists_ranked_gauge (hg : M.Plot g) (hi : g 0 ∈ V.patch i)
    (hz : ∀ᶠ t in 𝓝 0, g t ∈ (Z : Set X)) :
    ∃ R : Vec d → Mat r, AnalyticAt ℂ (pack ∘ R) 0 ∧ R 0 = 1 ∧
      ∀ᶠ t in 𝓝 0, g t ∈ V.patch i ∧ (R t).det ≠ 0 ∧
        (∀ p, step V.label (V.H i (g t)) p = step V.label (V.H i (g 0) * (R t)⁻¹) p) ∧
        (finrank ℂ (fderiv ℂ (pack ∘ R) t).toLinearMap.range : ℤ) ≤ V.data.p Z := by
  have hp := hg.eventually_of_near (V.openPatch i _ hi)
  obtain ⟨R, hR, h₀, hm⟩ := V.exists_plot_gauge hg hi rational_GL
    (hp.mono fun _ h => torus_invertible _ _ _ (V.polarized _ _ h).basis)
  have ha := analytic_pack_iff.mpr hR
  refine ⟨R, ha, h₀, ?_⟩
  filter_upwards [hp, hm.eventually_nhds, hz.eventually_nhds, hg.eventually_plot, ha.eventually_analyticAt]
    with t ht hm hz hg' ha
  have hq : AnalyticAt ℂ (fun s : Vec d => t + s) 0 := analyticAt_const.fun_add analyticAt_id
  have hqt : Tendsto (fun s : Vec d => t + s) (𝓝 0) (𝓝 t) := by
    simpa only [add_zero] using hq.continuousAt.tendsto
  have ht' : g (t + 0) ∈ V.patch i := by simpa only [add_zero] using ht
  obtain ⟨B, hB⟩ := V.transversality i d _ hg' (hg'.eventually_of_near (V.openPatch i _ ht'))
  have he := rank_eq_flagRank (R := fun s => R (t + s)) (V.polarized i _ hi).basis
    (ha.comp_of_eq hq (add_zero t))
    ((hqt.eventually hm).mono fun _ h => ⟨h.1, h.2.1⟩) hB.analytic hB.flags.self_of_nhds.1
    (((hqt.eventually hm).and hB.flags).mono fun _ h p => (h.1.2.2.2 p).symm.trans (h.2.2 p).symm)
  change finrank ℂ (fderiv ℂ (fun s => (pack ∘ R) (t + s)) 0).toLinearMap.range = _ at he
  rw [fderiv_comp_add_left (f := pack ∘ R), add_zero] at he
  exact ⟨ht, hm.self_of_nhds.1, hm.self_of_nhds.2.2.2, he.symm ▸ V.flagRank_le_period hg' (hqt.eventually hz) ht' hB⟩

end ZilberPink.Coordinates.Variation
