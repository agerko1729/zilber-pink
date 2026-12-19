import ZilberPink.MTGenericSection
import ZilberPink.SmoothPeriod

/-!
# Generic dimensions under pullback

All three maxima on a subvariety of the source agree with those on
the irreducible closure of its image. The source subvariety need
not be smooth and the map need not be proper.
-/

namespace ZilberPink.Coordinates

open Filter Set
open scoped Topology

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T] {n m r : ℕ}
  {M : ProjectiveModel X n} {N : ProjectiveModel T m} {f : T → X}

namespace ProjectiveModel

/-- On a relatively open piece of the image closure, every plot germ
in that closure has a plot lift in the source subvariety. -/
theorem RegularInCharts.exists_near_plot_lifts (hf : N.RegularInCharts M f) (Y : Subvariety T) :
    ∃ x ∈ (hf.imageClosure Y : Set X), M.Near x (fun z => ∀ (d : ℕ) (g : Vec d → X),
      g 0 = z → M.Plot g → (∀ᶠ t in 𝓝 0, g t ∈ (hf.imageClosure Y : Set X)) →
        ∃ a : Vec d → T, N.Plot a ∧ (∀ᶠ t in 𝓝 0, a t ∈ (Y : Set T)) ∧ f ∘ a =ᶠ[𝓝 0] g) := by
  classical
  obtain ⟨y, hy, i, j, q, _, hj, hq, _, hn⟩ := hf.exists_chart_section Y
  have ha : M.Near (f y) (fun z => M.rep z j ≠ 0 ∧ AnalyticAt ℂ q (M.chart j z)) :=
    ⟨j, hj, _, hq.eventually_analyticAt, fun _ h₁ h₂ => ⟨h₁, h₂⟩⟩
  refine ⟨f y, subset_closure ⟨y, hy, rfl⟩, (hn.near.and ha).mono ?_⟩
  intro z hh d g he hg hZ
  subst z
  let P := fun t u => u ∈ (Y : Set T) ∧ N.rep u i ≠ 0 ∧
    N.chart i u = q (M.chart j (g t)) ∧ f u = g t
  have hex : ∀ᶠ t in 𝓝 0, ∃ u, P t u :=
    ((hg.eventually_of_near hh.1).and hZ).mono fun _ h => (h.1 h.2).2
  let a := fun t => if ht : ∃ u, P t u then ht.choose else y
  have hA : ∀ᶠ t in 𝓝 0, P t (a t) := by
    filter_upwards [hex] with t ht
    simpa only [a, dif_pos ht] using ht.choose_spec
  refine ⟨a, ⟨i, hA.mono fun _ h => h.2.1, ?_⟩, hA.mono fun _ h => h.1,
    hA.mono fun _ h => h.2.2.2⟩
  exact (hh.2.2.comp_of_eq (hg.analytic_chart hh.2.1) rfl).congr (hA.mono fun _ h => h.2.2.1.symm)

end ProjectiveModel

namespace Variation

variable [IrreducibleSpace X] [IrreducibleSpace T] (V : Variation M r)
  (hf : N.RegularInCharts M f) (hs : M.Smooth) (Y : Subvariety T)

include hs in
theorem pullback_ranks :
    (V.pullback hf).data.g Y = V.data.g (hf.imageClosure Y) ∧
      (V.pullback hf).data.a Y = V.data.a (hf.imageClosure Y) := by
  obtain ⟨x, hx, hn⟩ := hf.exists_near_image Y
  exact V.pullback_ranks_of_near hf hs subset_closure hx hn

include hs in
theorem pullback_period : (V.pullback hf).data.p Y = V.data.p (hf.imageClosure Y) := by
  let W := V.pullback hf
  let Z := hf.imageClosure Y
  apply le_antisymm
  · obtain ⟨d, i, g, b, B, hg, hY, hi, hb, he, hk⟩ := (W.period_isGreatest Y).1
    exact (V.period_isGreatest Z).2 ⟨d, f i, f ∘ g, b, B, hf.preservesPlots hg,
      hY.mono fun t ht => subset_closure ⟨g t, ht, rfl⟩, hi, hb, he, hk⟩
  obtain ⟨x, hx, hn⟩ := hf.exists_near_plot_lifts Y
  apply (V.periodBoundGerm_iff_smooth hs hx _).mp
  refine hn.mono fun z h _ d g i B he hg hZ hi hB => ?_
  obtain ⟨a, ha, hY, hfa⟩ := h d g he hg hZ
  have h₀ : f (a 0) = z := hfa.eq_of_nhds.trans he
  have hBa : HorizontalFrame V.label (V.H i ∘ (f ∘ a)) B := by
    refine ⟨hB.analytic, ?_, hB.horizontal⟩
    filter_upwards [hB.flags, hfa] with t ht he'
    change f (a t) = g t at he'
    simpa only [Function.comp_apply, he'] using ht
  have hplot := hf.preservesPlots ha
  have hj := V.covers (f (a 0))
  obtain ⟨C, hC⟩ := V.transversality (f (a 0)) d (f ∘ a) hplot
    (hplot.eventually_of_near (V.openPatch _ _ hj))
  rw [flagRank_eq_of_flagKernel_eq hBa.flags.self_of_nhds.1 hC.flags.self_of_nhds.1
    (V.chart_flagKernel hplot hj (show f (a 0) ∈ V.patch i from h₀.symm ▸ hi) hBa hC)]
  exact W.flagRank_le_period ha hY (W.covers _) hC

end Variation
end ZilberPink.Coordinates
