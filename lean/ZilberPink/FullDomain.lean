import ZilberPink.AnalyticCritical
import ZilberPink.ParametrizedPeriods
import ZilberPink.DomainImageDimension
import ZilberPink.ConnectedDomain

/-!
# Full-dimensional period images

A relatively closed pullback of the period image to a flag
parameter ball that contains an open set fills the ball. Thus
the interior of a closed period image is also closed. A
regular period of full dimension supplies a nonempty interior,
and the domain quotient is connected.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter Metric DomainQuotient
open scoped Topology Matrix.Norms.Elementwise

variable {k : ℕ}

private theorem nonempty_interior_of_image {T : Set (Vec k)} {H : Vec k → Vec k}
    (h : AnalyticParametrizations T) (hH : AnalyticOnNhd ℂ H T) (hI : H '' T ∈ 𝓝 0) :
    (interior T).Nonempty := by
  obtain ⟨W, hw, hw', hm⟩ := _root_.mem_nhds_iff.mp hI
  obtain ⟨y, g, hg, he⟩ := (h.sectionCover hH).exists_section_of_nonmeagre
    (fun hm' => not_isMeagre_of_isOpen hw' ⟨0, hm⟩ (hm'.mono hw))
  have hid : H ∘ g =ᶠ[𝓝 y] id := he.mono fun _ hy => hy.2
  have hinj : Function.Injective (fderiv ℂ g y) := by
    have hi : Function.Injective (fderiv ℂ (H ∘ g) y) := by
      rw [hid.fderiv_eq, fderiv_id]
      exact Function.injective_id
    rw [fderiv_comp y (hH _ he.self_of_nhds.1).differentiableAt hg.differentiableAt] at hi
    exact fun _ _ hh => hi (congrArg (fderiv ℂ H (g y)) hh)
  have hsur : (fderiv ℂ g y).range = ⊤ :=
    LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hinj)
  refine ⟨g y, mem_interior_iff_mem_nhds.mpr ?_⟩
  rw [← hg.hasStrictFDerivAt.map_nhds_eq_of_surj hsur, Filter.mem_map]
  exact he.mono fun _ hy => hy.1

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
  (V : Variation M r) {z : X} {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ)
  {Y : Subvariety X} (hs : M.Smooth)
  (ho : IsOpenQuotientMap (project (Γ := Γ) (D := V.hodgeDomain z)))
  (hc : IsClosed (V.domainPeriodImage hΓ (V.hodgeDomain z) Y))

omit [IrreducibleSpace X] in
include ho in
theorem covers_domain {C : V.hodgeDomain z} (L : Parameter C k)
    {U : Set (Vec k)} (hu : U ∈ 𝓝 0) : L.toQuotient Γ '' U ∈ 𝓝 (project (Γ := Γ) C) := by
  have ht : Tendsto (fun B : V.hodgeDomain z => L.param B.val.val) (𝓝 C) (𝓝 0) := by
    rw [← L.param_center]
    exact L.analyticParam.continuousAt.tendsto.comp
      ((continuous_subtype_val.comp continuous_subtype_val).tendsto C)
  have h := ho.isOpenMap.image_mem_nhds ((L.eventually_recovers_class (Γ := Γ)).and (ht.eventually hu))
  exact mem_of_superset h (fun _ ⟨B, hb, he⟩ => ⟨_, hb.2, hb.1.trans he⟩)

include ho hc in
private theorem full_period_ball {C : V.hodgeDomain z} (L : Parameter C k)
    {ε : ℝ} (he : 0 < ε) (hf : AnalyticOnNhd ℂ (fun t => (L.lift t).val.val) (ball 0 ε)) :
    let A := V.domainPeriodImage hΓ (V.hodgeDomain z) Y
    let T := {t ∈ ball 0 ε | L.toQuotient Γ t ∈ A}
    AnalyticParametrizations T ∧ ((interior T).Nonempty → project C ∈ interior A) := by
  let A := V.domainPeriodImage hΓ (V.hodgeDomain z) Y
  let T := {t ∈ ball 0 ε | L.toQuotient Γ t ∈ A}
  have ha : AnalyticParametrizations T :=
    V.parametrizations_period_preimage hΓ (F := fun t => (L.lift t).val) isOpen_ball hf Y
  refine ⟨ha, fun h => ?_⟩
  have hw : IsOpen (ball 0 ε \ T) := by
    refine isOpen_iff_mem_nhds.mpr fun t ⟨ht, hm⟩ => ?_
    have hq : ContinuousAt (L.toQuotient Γ) t := ho.continuous.continuousAt.comp
      (tendsto_subtype_rng.mpr (tendsto_subtype_rng.mpr (hf t ht).continuousAt))
    have hn : L.toQuotient Γ t ∈ Aᶜ := fun hy => hm ⟨ht, hy⟩
    filter_upwards [isOpen_ball.mem_nhds ht, hq (hc.isOpen_compl.mem_nhds hn)] with y hy hy'
    exact ⟨hy, fun hh => hy' hh.2⟩
  have hall : T = ball 0 ε := ha.eq_of_interior (convex_ball _ _) (fun _ ht => ht.1) hw h
  apply mem_interior_iff_mem_nhds.mpr
  refine mem_of_superset (V.covers_domain ho L (ball_mem_nhds _ he)) ?_
  rintro _ ⟨s, hs, rfl⟩
  exact (show s ∈ T from hall.symm ▸ hs).2

include hs ho hc in
theorem full_domainPeriodImage_of_interior (hn : (interior (V.domainPeriodImage hΓ (V.hodgeDomain z) Y)).Nonempty) :
    V.domainPeriodImage hΓ (V.hodgeDomain z) Y = univ := by
  let A := V.domainPeriodImage hΓ (V.hodgeDomain z) Y
  have hcl : IsClosed (interior A) := by
    apply isClosed_of_closure_subset
    intro p hp
    obtain ⟨C, rfl⟩ := surjective_project p
    obtain ⟨L⟩ := V.exists_hodgeParameter hs C
    obtain ⟨ε, he, hf⟩ := Metric.mem_nhds_iff.mp L.analytic.eventually_analyticAt
    apply (V.full_period_ball hΓ ho hc L he (fun _ ht => hf ht)).2
    obtain ⟨_, ⟨t, ht, rfl⟩, hm⟩ := mem_closure_iff_nhds.mp hp _ (V.covers_domain ho L (ball_mem_nhds _ he))
    have hq : ContinuousAt (L.toQuotient Γ) t := ho.continuous.continuousAt.comp
      (tendsto_subtype_rng.mpr (tendsto_subtype_rng.mpr (hf ht).continuousAt))
    exact ⟨t, mem_interior_iff_mem_nhds.mpr (inter_mem (isOpen_ball.mem_nhds ht)
      (hq (mem_interior_iff_mem_nhds.mp hm)))⟩
  letI := V.pathConnectedSpace_hodgeDomain hs z Γ
  have he := (isClopen_iff.mp ⟨hcl, isOpen_interior⟩).resolve_left hn.ne_empty
  exact eq_univ_of_forall fun x => interior_subset (he.symm ▸ mem_univ x)

include hs ho hc in
theorem full_domainPeriodImage_of_regular {p : DomainQuotient Γ (V.hodgeDomain z)}
    (hr : Regular (closure (V.domainPeriodImage hΓ (V.hodgeDomain z) Y)) p (V.data.a (whole X)).toNat) :
    V.domainPeriodImage hΓ (V.hodgeDomain z) Y = univ := by
  apply V.full_domainPeriodImage_of_interior hΓ hs ho hc
  rw [hc.closure_eq] at hr
  obtain ⟨f, g, ⟨C, rfl, H, hH, hv⟩, hg, _, hg₀, hfg, _⟩ := hr
  obtain ⟨L⟩ := V.exists_hodgeParameter hs C
  let F := fun t => H (L.lift t).val.val
  have hf : AnalyticAt ℂ F 0 := hH.comp_of_eq L.analytic (by rw [L.center])
  have ht : Tendsto L.lift (𝓝 0) (𝓝 C) := by
    simpa only [L.center] using L.continuousAt_lift.tendsto
  obtain ⟨ε, he, hu⟩ := Metric.mem_nhds_iff.mp
    (L.analytic.eventually_analyticAt.and (hf.eventually_analyticAt.and (ht.eventually hv)))
  let T := {t ∈ ball 0 ε | L.toQuotient Γ t ∈ V.domainPeriodImage hΓ (V.hodgeDomain z) Y}
  obtain ⟨ha, hall⟩ := V.full_period_ball hΓ ho hc L he (fun _ hx => (hu hx).1)
  refine ⟨project C, hall (nonempty_interior_of_image (H := F) ha (fun _ hx => (hu hx.1).2.1) ?_)⟩
  have hq : Tendsto g (𝓝 0) (𝓝 (project C)) := hg₀ ▸ hg.tendsto
  filter_upwards [hfg, hq.eventually (V.covers_domain ho L (ball_mem_nhds _ he))] with t ht hv
  obtain ⟨s, hs, heq⟩ := hv
  have hmem : s ∈ T := ⟨hs, heq.symm ▸ ht.1⟩
  exact ⟨s, hmem, ((hu hs).2.2 hmem.2).trans ((congrArg f heq).trans ht.2)⟩

theorem full_hodgePeriodImage_compact
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u)
    (hI : ∀ e ∈ Γ, e.integral) (hN : ∀ e ∈ Γ, MapsTo e.act (V.genericGroup z) (V.genericGroup z))
    (hs : M.Smooth) (hk : M.ClassicallyCompact) (hp : V.data.p Y = V.data.a (whole X)) :
    V.domainPeriodImage hΓ (V.hodgeDomain z) Y = univ := by
  have hc : IsClosed (V.domainPeriodImage hΓ (V.hodgeDomain z) Y) :=
    (V.isClosed_polarizedPeriodImage hΓ hs hk hQ hI Y).preimage continuous_subtype_val
  obtain ⟨x, hx⟩ := Y.isIrreducible.nonempty
  have hm : V.hodgePeriodMap hΓ hs (M.point x) ∈ V.domainPeriodImage hΓ (V.hodgeDomain z) Y := by
    rw [V.hodgePeriodImage_eq hΓ hs]
    exact ⟨M.point x, hx, rfl⟩
  obtain ⟨p, _, _, hr⟩ := mem_closure_iff.mp (V.dense_regular_hodgePeriodImage hΓ hQ hI hN hs hk Y hm)
    univ isOpen_univ (mem_univ _)
  rw [hp] at hr
  exact V.full_domainPeriodImage_of_regular hΓ hs (V.isOpenQuotientMap_hodgeDomain hQ hN hs) hc hr

theorem full_domainPeriodImage_compact (hs : M.Smooth) (hΓ : V.monodromyGroup z ≤ Γ)
    (hl : V.DomainLevel hs z Γ) (hk : M.ClassicallyCompact) (hp : V.data.p Y = V.data.a (whole X)) :
    V.domainPeriodImage hΓ (V.hodgeDomain z) Y = univ := by
  obtain ⟨p, _, hr⟩ := (V.exists_regular_domainPeriodImage_iff hs hΓ hl hk Y (V.data.a (whole X)).toNat).mpr
    (congrArg Int.toNat hp.symm)
  exact V.full_domainPeriodImage_of_regular hΓ hs (V.isOpenQuotientMap_domain hs hΓ hl)
    (V.isClosed_domainPeriodImage_compact hs hΓ hl hk Y) hr

theorem surjective_hodgePeriodMap_compact (hs : M.Smooth) (hΓ : V.monodromyGroup z ≤ Γ)
    (hl : V.DomainLevel hs z Γ) (hk : M.ClassicallyCompact) (hp : V.data.p (whole X) = V.data.a (whole X)) :
    Function.Surjective (V.hodgePeriodMap hΓ hs) := by
  have h := V.full_domainPeriodImage_compact hs hΓ hl hk hp
  rw [V.hodgePeriodImage_eq hΓ hs] at h
  intro p
  obtain ⟨x, _, hx⟩ := h.symm ▸ mem_univ p
  exact ⟨x, hx⟩

end ZilberPink.Coordinates.Variation
