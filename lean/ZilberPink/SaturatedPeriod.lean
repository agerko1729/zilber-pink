import ZilberPink.ChosenQuotient
import ZilberPink.FlagCoordinates
import ZilberPink.FullRankImage
import ZilberPink.RegularMaxima

/-!
# Period rank on a saturated proper closed set

If a plot on a subvariety realizes the maximal period rank of
the base, it locally realizes all nearby flags in one marking.
The points with equal flags have the same period class and the
same group dimension. A proper closed preimage in the base
therefore contains no such subvariety.
-/

namespace ZilberPink.Coordinates.Variation

open Filter LowerGauge Module Set
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r d : ℕ}
  {M : ProjectiveModel X n} (V : Variation M r) {i z : X} {Y : Subvariety X}

attribute [local instance] ProjectiveModel.pathConnected_points

private theorem periodMap_eq_on_plot {f : Vec d → X} (hf : M.Plot f) (hi : f 0 ∈ V.patch i) (z : X) :
    ∃ U ∈ 𝓝 (0 : Vec d), ∀ u ∈ U, ∀ v ∈ U,
      (∀ p, step V.label (V.H i (f u)) p = step V.label (V.H i (f v)) p) →
      V.periodMap z (f u) = V.periodMap z (f v) := by
  letI := M.pathConnected_points
  obtain ⟨B, hB⟩ := V.transversality i d f hf (hf.eventually_of_near (V.openPatch i _ hi))
  obtain ⟨e, he⟩ := V.plot_in_marked_fiber hf hi hB (PathConnectedSpace.somePath (M.point (f 0)) (M.point z))
  refine ⟨_, he.and hB.flags, fun u hu v hv h => ?_⟩
  let T : InvertibleFrame r := ⟨e.l * B u, hu.1.1⟩
  have h₁ : V.periodMap z (f u) = V.periodClass z T :=
    (V.periodMap_eq_periodClass_iff z (f u) T).mpr hu.1.2
  rw [h₁, eq_comm, V.periodMap_eq_periodClass_iff]
  obtain ⟨γ, hγ⟩ := hv.1.2
  refine ⟨γ, fun p => ?_⟩
  have hp : step V.label (B u) p = step V.label (B v) p :=
    (hu.2.2 p).trans ((h p).trans (hv.2.2 p).symm)
  rw [← hγ p]
  exact (columnSpace_mul _ _ _).trans ((congrArg (e.l.mulVec '' ·) hp).trans (columnSpace_mul _ _ _).symm)

omit [IrreducibleSpace X] in
private theorem rank_of_gauge {R : X → Mat r} {C : Mat r} (hC : C.det ≠ 0)
    {f : Vec d → X} (hf : M.Plot f) {B : Vec d → Mat r} (hB : HorizontalFrame V.label (V.H i ∘ f) B)
    (ha : M.GermAnalytic (pack ∘ R) (f 0))
    (hm : M.Near (f 0) (fun y => y ∈ V.patch i ∧ (R y).det ≠ 0 ∧
      (∀ j k, V.label k ≤ V.label j → R y j k = (1 : Mat r) j k) ∧
      ∀ p, step V.label (V.H i y) p = step V.label (C * (R y)⁻¹) p)) :
    finrank ℂ (fderiv ℂ (pack ∘ R ∘ f) 0).toLinearMap.range = flagRank V.label B := by
  have ht := hf.eventually_of_near hm
  exact rank_eq_flagRank (R := R ∘ f) hC (ha.plot hf)
    (ht.mono fun _ h => ⟨h.2.1, h.2.2.1⟩) hB.analytic hB.flags.self_of_nhds.1
    ((ht.and hB.flags).mono fun _ h p => (h.1.2.2.2 p).symm.trans (h.2.2 p).symm)

omit [IrreducibleSpace X] in
private theorem dimPointLie_le_of_flagFiber {x y : X} (hx : x ∈ V.patch i)
    (hy : y ∈ V.flagFiber i x) : V.dimPointLie y ≤ V.dimPointLie x := by
  have h := V.transported_rank (V.markedGroup_rational hx)
    (V.orbit_le_transported hx (V.fiber_le_orbit hx hy))
  exact h.trans_eq (V.chart_finrank hx).symm

/-- A plot attaining full rank represents all nearby period values.
The prescribed destination can be just a relatively open set. -/
theorem near_periodMap_of_full_plot (hs : M.Smooth) {S : Set X} {f : Vec d → X} {B : Vec d → Mat r}
    (hf : M.Plot f) (hy : ∀ᶠ t in 𝓝 0, f t ∈ V.patch i ∧ f t ∈ S)
    (hB : HorizontalFrame V.label (V.H i ∘ f) B) (hfull : V.data.p (whole X) ≤ (flagRank V.label B : ℤ))
    (z : X) : M.Near (f 0) (fun y => ∃ w ∈ S, V.periodMap z w = V.periodMap z y ∧
      V.dimPointLie y = V.dimPointLie w) := by
  classical
  have hi := hy.self_of_nhds.1
  obtain ⟨A⟩ := hs.2.exists_local_plot (f 0)
  obtain ⟨R, ha, _, hm⟩ := V.exists_germ_lower_gauge A hi
  have hC := (V.polarized i _ hi).basis
  let F := pack ∘ R ∘ A.g
  have hF : AnalyticAt ℂ F 0 := (A.center.symm ▸ ha).plot A.plot
  obtain ⟨_, hchart, he⟩ := A.factor hf (.of_forall fun _ => mem_univ _)
  let q := A.q ∘ M.chart A.j ∘ f
  have hq : AnalyticAt ℂ q 0 := A.analytic.comp_of_eq hchart rfl
  have h₀ : q 0 = 0 := A.origin
  have heq : F ∘ q =ᶠ[𝓝 0] pack ∘ R ∘ f := he.mono fun _ h => congrArg (pack ∘ R) h.symm
  have hdim : (finrank ℂ (fderiv ℂ (F ∘ q) 0).toLinearMap.range : ℤ) = (flagRank V.label B : ℤ) := by
    rw [heq.fderiv_eq, V.rank_of_gauge hC hf hB ha hm]
  have hev {P : X → Prop} (hp : M.Near (f 0) P) : ∀ᶠ u in 𝓝 0, P (A.g u) :=
    A.plot.eventually_of_near (A.center.symm ▸ hp)
  have hnear := hev (ha.near.and hm.near)
  have hr : ∀ᶠ u in 𝓝 0, finrank ℂ (fderiv ℂ F u).toLinearMap.range ≤
      finrank ℂ (fderiv ℂ (F ∘ q) 0).toLinearMap.range := by
    filter_upwards [A.plot.eventually_plot, hnear] with u hplot hh
    let g := fun t => A.g (u + t)
    have hc : g 0 = A.g u := congrArg A.g (add_zero u)
    have hgi : g 0 ∈ V.patch i := hc.symm ▸ hh.2.self.1
    obtain ⟨D, hD⟩ := V.transversality i _ g hplot (hplot.eventually_of_near (V.openPatch i _ hgi))
    have hd := V.rank_of_gauge (f := g) hC hplot hD (hc.symm ▸ hh.1) (hc.symm ▸ hh.2)
    change finrank ℂ (fderiv ℂ (fun t => F (u + t)) 0).toLinearMap.range = _ at hd
    rw [fderiv_comp_add_left, add_zero] at hd
    apply Int.ofNat_le.mp
    rw [hd, hdim]
    exact (V.flagRank_le_period (Z := whole X) hplot (.of_forall fun _ => mem_univ _) hgi hD).trans hfull
  obtain ⟨U, hU, hper⟩ := V.periodMap_eq_on_plot A.plot (A.center.symm ▸ hi) z
  have ht : Tendsto q (𝓝 0) (𝓝 0) := by simpa only [h₀] using hq.continuousAt.tendsto
  have hb := (ht.eventually hU).and (he.and (hy.and (hf.eventually_of_near hm)))
  have him := ConstantRank.eventually_image_of_full_rank hF hq h₀ hr hb
  apply A.near_of_eventually
  filter_upwards [him, hU, hnear] with u hval hu hh
  obtain ⟨t, ⟨htU, he', hyt, hmt⟩, hsame⟩ := hval
  have hpoint : f t = A.g (q t) := he'
  have hR : R (f t) = R (A.g u) := hpoint.symm ▸ pack_injective hsame
  have hstep (p : ℤ) : step V.label (V.H i (f t)) p = step V.label (V.H i (A.g u)) p := by
    rw [hmt.2.2.2 p, hh.2.self.2.2.2 p, hR]
  refine ⟨f t, hyt.2, ?_, le_antisymm (V.dimPointLie_le_of_flagFiber hmt.1 ⟨hh.2.self.1, hstep⟩)
    (V.dimPointLie_le_of_flagFiber hh.2.self.1 ⟨hmt.1, fun p => (hstep p).symm⟩)⟩
  rw [hpoint]
  exact hper (q t) htU u hu (hpoint ▸ hstep)

/-- A subvariety realizing full period rank contains representatives
of all nearby period classes at some center. -/
theorem near_periodMap_of_full_rank (hs : M.Smooth) (hfull : V.data.p (whole X) ≤ V.data.p Y)
    (z : X) : ∃ x ∈ (Y : Set X), M.Near x (fun y => ∃ w ∈ (Y : Set X),
      V.periodMap z w = V.periodMap z y ∧ V.dimPointLie y = V.dimPointLie w) := by
  classical
  obtain ⟨i, f, B, hf, hy, hB, hk⟩ :=
    Nat.findGreatest_spec (Nat.zero_le (r * r)) (V.periodTest_zero Y.isIrreducible.1)
  have hmax : (flagRank V.label B : ℤ) = V.data.p Y :=
    congrArg (fun n : ℕ => (n : ℤ)) (flagRank_eq_dim hB.flags.self_of_nhds.1 hk)
  exact ⟨f 0, hy.self_of_nhds.2, V.near_periodMap_of_full_plot hs hf hy hB (hfull.trans_eq hmax.symm) z⟩

/-- Full period rank implies full generic point-group dimension. -/
theorem group_eq_of_full_period (hs : M.Smooth) (hp : V.data.p Y = V.data.p (whole X)) :
    V.data.g Y = V.data.g (whole X) := by
  obtain ⟨z, _⟩ := Y.isIrreducible.nonempty
  obtain ⟨x, _, hnear⟩ := V.near_periodMap_of_full_rank hs hp.ge z
  obtain ⟨y, _, ⟨w, hw, _, he⟩, hg, _⟩ := V.exists_maxima_near hs (Y := whole X) (mem_univ x) hnear
  exact le_antisymm (V.group_mono (le_whole Y)) ((V.group_isGreatest Y).2 ⟨w, hw, he.symm.trans hg⟩)

/-- Any proper Zariski closed preimage of a chosen period-map test
contains only subvarieties of strictly smaller period rank. -/
theorem period_lt_of_chosen_preimage {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ)
    (hs : M.Smooth) {T : Set (FlagQuotient V.label Γ)}
    (hA : IsClosed (V.chosenPeriodMap hΓ ⁻¹' T)) (hn : V.chosenPeriodMap hΓ ⁻¹' T ≠ univ)
    (hY : (Y : Set X) ⊆ V.chosenPeriodMap hΓ ⁻¹' T) : V.data.p Y < V.data.p (whole X) := by
  by_contra! h
  obtain ⟨x, _, hh⟩ := V.near_periodMap_of_full_rank hs h z
  have hnear : M.Near x (fun y => V.chosenPeriodMap hΓ y ∈ T) := by
    refine hh.mono fun y hy => ?_
    obtain ⟨w, hw, he, _⟩ := hy
    have he' : V.chosenPeriodMap hΓ w = V.chosenPeriodMap hΓ y := congrArg (V.toFlagQuotient hΓ) he
    rw [← he']
    exact hY hw
  have hn' : ¬ (whole X : Set X) ⊆ V.chosenPeriodMap hΓ ⁻¹' T := fun h => hn (eq_univ_of_univ_subset h)
  have hcl : M.point x ∈ closure (M.value ⁻¹' ((whole X : Set X) \ (V.chosenPeriodMap hΓ ⁻¹' T))) := by
    rw [M.closure_diff hA hn']
    exact mem_univ _
  have he := (M.eventually_point_iff x (fun w => V.chosenPeriodMap hΓ (M.value w) ∈ T)).mpr hnear
  obtain ⟨w, hw, hw'⟩ := ((mem_closure_iff_frequently.mp hcl).and_eventually he).exists
  exact hw.2 hw'

end ZilberPink.Coordinates.Variation
