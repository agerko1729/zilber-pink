import ZilberPink.DominatingPlots
import ZilberPink.FlagRankSemicontinuity
import ZilberPink.PlotLift
import ZilberPink.ShiftFrame

/-!
# A smooth dominating model detects all period ranks

Even a plot contained in the singular locus lifts around some
nearby parameters. Lower semicontinuity of the flag rank lets
these lifts bound the rank at the center.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r) {Y : Subvariety X}
    (D : DominatingModel M (Y : Set X))

theorem period_le_of_modelPeriodBound (p : ℤ) (h : V.ModelPeriodBound D p) :
    V.data.p Y ≤ p := by
  classical
  obtain ⟨i, g, B, hg, hy, hb, hk⟩ :=
    Nat.findGreatest_spec (Nat.zero_le (r * r)) (V.periodTest_zero Y.isIrreducible.1)
  have he : (flagRank V.label B : ℤ) = V.data.p Y :=
    congrArg (fun n : ℕ => (n : ℤ)) (flagRank_eq_dim hb.flags.self_of_nhds.1 hk)
  have hl := ProjectiveModel.frequently_plot_lift D.smooth D.regular.preservesPlots hg
    (hy.mono fun t ht => D.range_eq.symm.subset ht.2)
  have hm := V.eventually_horizontalFrame hg hy.self_of_nhds.1 hb
  have hr := eventually_flagRank_le V.label hb.analytic hb.flags.self_of_nhds.1
  obtain ⟨t, ⟨a, ha, heq⟩, ht, hB, hk'⟩ := (hl.and_eventually (hy.and (hm.and hr))).exists
  have ha₀ : D.f (a 0) = g t := by simpa using heq.self_of_nhds
  have hA : HorizontalFrame V.label (V.H i ∘ D.f ∘ a) (fun s => B (t + s)) := by
    refine ⟨hB.analytic, ?_, hB.horizontal⟩
    filter_upwards [hB.flags, heq] with s hs he'
    change D.f (a s) = g (t + s) at he'
    simpa only [Function.comp_apply, he'] using hs
  rw [← he]
  exact (Int.ofNat_le.mpr hk').trans (h ha (ha₀.symm ▸ ht.1) hA)

/-- The maximum over plots in the image is the period dimension
of the pulled-back variation on the model. -/
theorem modelPeriodRank_eq : V.modelPeriodRank D = V.data.p Y :=
  le_antisymm (V.modelPeriodRank_le_period D)
    (V.period_le_of_modelPeriodBound D _ ((V.modelPeriodBound_iff D _).mpr le_rfl))

attribute [local instance] DominatingModel.irreducibleSpace

/-- Any choice of markings on the smooth source gives the
same three maxima as the image. Source dimension need not
be preserved by a dominating model. -/
theorem modelVariation_ranks (c : D.Y → X) (hc : ∀ y, D.f y ∈ V.patch (c y)) :
    let W := V.modelVariation D c hc
    W.data.g (whole D.Y) = V.data.g Y ∧ W.data.a (whole D.Y) = V.data.a Y ∧
      W.data.p (whole D.Y) = V.data.p Y := by
  let W := V.modelVariation D c hc
  have hi {T : Type} (g : X → T) (w : D.Y → T) (h : ∀ y, w y = g (D.f y)) :
      w '' (whole D.Y : Set D.Y) = g '' (Y : Set X) := by
    change w '' univ = _
    have he : w = g ∘ D.f := funext h
    rw [he, image_comp, image_univ, D.range_eq]
  have hg := W.group_isGreatest (whole D.Y)
  rw [hi (fun x => Module.finrank ℂ (V.pointLieSpace x)) (fun y => Module.finrank ℂ (W.pointLieSpace y))
    (fun y => (V.chart_finrank (hc y)).symm)] at hg
  have ha := W.domain_isGreatest (whole D.Y)
  rw [hi V.pointOrbitRank W.pointOrbitRank (fun y => (V.chart_orbitRank (hc y)).symm)] at ha
  exact ⟨hg.unique (V.group_isGreatest Y), ha.unique (V.domain_isGreatest Y),
    ((V.modelVariation_period_isGreatest D c hc).unique (V.modelPeriodRank_isGreatest D)).trans
      (V.modelPeriodRank_eq D)⟩

end ZilberPink.Coordinates.Variation
