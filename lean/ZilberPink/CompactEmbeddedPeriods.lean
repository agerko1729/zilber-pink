import ZilberPink.RationalEmbedding
import ZilberPink.DomainImageDimension
import ZilberPink.CompactDomainGerms
import ZilberPink.PeriodCoordinateRanks
import ZilberPink.GenericPeriodRank
import ZilberPink.ImageDirection

/-!
# Compact presentations of embedded period images

Near an attained class, finitely many compact parts of source
charts cover the image germ. In each chart the holomorphic map
has maximal rank equal to the intrinsic period rank on a dense
set, even at levels with finite stabilizers.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter Module DomainQuotient
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n k r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) {z : X} {Γ : Subgroup (RationalChange r)}
    (hΓ : V.monodromyGroup z ≤ Γ)
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u)
    (hI : ∀ e ∈ Γ, e.integral) (hN : ∀ e ∈ Γ, MapsTo e.act (V.genericGroup z) (V.genericGroup z))
    {x : DomainQuotient Γ (V.hodgeDomain z)}

include hs hQ hI in
theorem germAnalytic_of_quotientHolomorphic {D : Set (polarizedFrames V.weight V.label (V.Q z))}
    (hD : LocallySaturated Γ D) (hm : ∀ t : M.Points, V.polarizedPeriodMap hΓ t ∈ PolarizedQuotient.mk Γ '' D)
    {u : X} {f : DomainQuotient Γ D → Vec k}
    (hf : Holomorphic univ (V.domainPeriodMap hΓ D hm (M.point u)) f) :
    M.GermAnalytic (f ∘ V.domainPeriodMap hΓ D hm ∘ M.point) u := by
  classical
  let v : PolarizedQuotient V.weight V.label (V.Q z) Γ → Vec k := fun y =>
    if h : y ∈ PolarizedQuotient.mk Γ '' D then f ⟨y, h⟩ else 0
  have hv (t : DomainQuotient Γ D) : v t.val = f t := dif_pos t.property
  have he : v ∘ Subtype.val = f := funext hv
  rw [← he, holomorphic_iff hQ hD] at hf
  obtain ⟨g, hg, he⟩ := hf.exists_extension hQ hI
  obtain ⟨j, hj, a, ha, heq⟩ := V.germAnalytic_of_frameHolomorphic hΓ hQ hs hg
  have hn : M.Near u (fun t => g (V.polarizedPeriodMap hΓ (M.point t)) = f (V.domainPeriodMap hΓ D hm (M.point t))) := by
    apply (M.eventually_point_iff u (fun y => g (V.polarizedPeriodMap hΓ y) = f (V.domainPeriodMap hΓ D hm y))).mp
    filter_upwards [(V.continuous_polarizedPeriodMap hΓ hs).continuousAt.tendsto.eventually he] with y hy
    exact (hy ⟨V.domainPeriodMap hΓ D hm y, mem_univ _, rfl⟩).trans (hv (V.domainPeriodMap hΓ D hm y))
  exact ⟨j, hj, a, ha, (hn.and heq).mono fun _ h => h.1.symm.trans h.2⟩

include hQ hI hN in
theorem germAnalytic_of_hodgeHolomorphic {u : X} {f : DomainQuotient Γ (V.hodgeDomain z) → Vec k}
    (hf : Holomorphic univ (V.hodgePeriodMap hΓ hs (M.point u)) f) :
    M.GermAnalytic (f ∘ V.hodgePeriodMap hΓ hs ∘ M.point) u :=
  V.germAnalytic_of_quotientHolomorphic hs hΓ hQ hI (V.hodgeDomain_locallySaturated hQ hN hs)
    (V.period_mem_hodgeDomain hΓ hs) hf

private structure CompactPiece (S : Set (Vec k)) (p : ℕ) where
  B : AnalyticImageMap k p
  K : Set (Vec B.d)
  compact : IsCompact K
  subset : K ⊆ B.U
  maps : MapsTo B.f B.U S
  full : ∀ t ∈ B.U, ∃ᶠ u in 𝓝 t, finrank ℂ (fderiv ℂ B.f u).toLinearMap.range = p

include hs in
private theorem exists_compact_piece {u : X} {F : X → Vec k} {S : Set (Vec k)}
    (hn : M.Near u (fun y => M.GermAnalytic F y ∧ M.Near y (fun t => F t = F y ↔ t ∈ V.flagFiber y y)))
    (hm : M.Near u (fun y => F y ∈ S)) :
    ∃ B : CompactPiece S (V.data.p (whole X)).toNat, M.Near u (fun y => F y ∈ B.B.f '' B.K) := by
  obtain ⟨A⟩ := hs.2.exists_local_plot u
  have ha := (A.center.symm ▸ hn.self.1).plot A.plot
  obtain ⟨hr, ht⟩ := V.rank_separating_period_coordinates hs A hn
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp (ha.eventually_analyticAt.and
    (hr.and (A.plot.eventually_of_near (A.center.symm ▸ hm))))
  let B : AnalyticImageMap k (V.data.p (whole X)).toNat :=
    ⟨_, F ∘ A.g, Metric.ball 0 ε, Metric.isOpen_ball, fun _ h => (he h).1, fun _ h => (he h).2.1⟩
  have hu : B.U ∈ 𝓝 (0 : Vec B.d) := Metric.ball_mem_nhds _ hε
  obtain ⟨K, h₀, hsub, hK⟩ := LocallyCompactSpace.local_compact_nhds _ _ hu
  obtain ⟨v, hv, hvU⟩ := (ht.and_eventually hu).exists
  have hd := (isOpen_dense_derivative_rank B.isOpen (convex_ball _ _).isPreconnected B.analytic ⟨v, hvU, hv⟩).2
  have hfull (t : Vec B.d) (ht : t ∈ B.U) :
      ∃ᶠ y in 𝓝 t, finrank ℂ (fderiv ℂ B.f y).toLinearMap.range = (V.data.p (whole X)).toNat := by
    have hf := mem_closure_iff_frequently.mp (hd ⟨t, ht⟩)
    intro hn
    obtain ⟨s, hs, hn⟩ := (hf.and_eventually ((continuous_subtype_val.tendsto ⟨t, ht⟩).eventually hn)).exists
    exact hn ((B.rank_le _ s.property).antisymm hs)
  refine ⟨⟨B, K, hK, hsub, fun _ h => (he h).2.2, hfull⟩, A.near_of_eventually ?_⟩
  exact Eventually.mono h₀ fun t ht => ⟨t, ht, rfl⟩

include hs hQ hI in
theorem compact_embedded_image {D : Set (polarizedFrames V.weight V.label (V.Q z))}
    (hD : LocallySaturated Γ D) (hm : ∀ t : M.Points, V.polarizedPeriodMap hΓ t ∈ PolarizedQuotient.mk Γ '' D)
    [LocallyCompactSpace (DomainQuotient Γ D)] {x : DomainQuotient Γ D}
    (hk : M.ClassicallyCompact) (L : EmbeddingChart x k)
    (hx : x ∈ V.domainPeriodImage hΓ D (whole X)) :
    Nonempty (CompactImagePresentation (L.coord '' (V.domainPeriodImage hΓ D (whole X) ∩ L.region))
      (L.coord x) (V.data.p (whole X)).toNat) := by
  classical
  letI := M.compactSpace_points_iff.mpr hk
  letI := PolarizedQuotient.t2Space (w := V.weight) (a := V.label) Γ hQ hI
  let A := V.domainPeriodImage hΓ D (whole X)
  let S := L.coord '' (A ∩ L.region)
  let P := V.domainPeriodMap hΓ D hm
  let F := L.coord ∘ P ∘ M.point
  let U := (P ∘ M.point) ⁻¹' L.region
  have hc : Continuous P := V.continuous_domainPeriodMap hΓ D hm hs
  have ho (u : X) (hu : u ∈ U) : M.Near u (· ∈ U) :=
    (M.eventually_point_iff u (fun y => P y ∈ L.region)).mp ((hc.tendsto _).eventually (L.isOpen.mem_nhds hu))
  have hA : A = P '' univ := V.domainPeriodImage_eq_image hΓ D hm (whole X)
  have hn (u : X) (hu : u ∈ U) :
      M.GermAnalytic F u ∧ M.Near u (fun t => F t = F u ↔ t ∈ V.flagFiber u u) := by
    refine ⟨V.germAnalytic_of_quotientHolomorphic hs hΓ hQ hI hD hm (L.holomorphic _ hu), ?_⟩
    refine ((ho u hu).and (V.near_polarizedPeriod_eq_iff hΓ hQ hI hs (V.covers u))).mono fun t ht => ?_
    have he : F t = F u ↔ P (M.point t) = P (M.point u) :=
      ⟨L.injective ht.1 hu, congrArg L.coord⟩
    exact he.trans (Subtype.ext_iff.trans ht.2)
  have hm (u : X) (hu : u ∈ U) : F u ∈ S :=
    ⟨P (M.point u), ⟨hA.symm ▸ mem_image_of_mem P (mem_univ _), hu⟩, rfl⟩
  let I := CompactPiece S (V.data.p (whole X)).toNat
  let W := fun B : I => interior ((L.coord ∘ P) ⁻¹' (B.B.f '' B.K))
  obtain ⟨K, hK, hsub, hk⟩ := LocallyCompactSpace.local_compact_nhds x _ (L.isOpen.mem_nhds L.mem)
  have hcov : P ⁻¹' K ⊆ ⋃ B, W B := by
    intro u hu
    have hu' := ho (M.value u) (hsub hu)
    obtain ⟨B, hB⟩ := V.exists_compact_piece hs (hu'.mono hn) (hu'.mono hm)
    exact mem_iUnion.mpr ⟨B, mem_interior_iff_mem_nhds.mpr ((M.eventually_point_iff _ _).mpr hB)⟩
  obtain ⟨T, hT⟩ := (hk.isClosed.preimage hc).isCompact.elim_finite_subcover W (fun _ => isOpen_interior) hcov
  refine ⟨⟨↥T, inferInstance, fun i => i.val.B, fun i => i.val.K, fun i => i.val.compact,
    fun i => i.val.subset, fun i => i.val.maps, ?_, fun i => i.val.full⟩⟩
  have h₀ : L.coord x ∈ S := ⟨x, ⟨hx, L.mem⟩, rfl⟩
  have ht : Tendsto L.recover (𝓝[S] (L.coord x)) (𝓝 x) := by
    have h := L.continuous_recover.mono (image_mono inter_subset_right) _ h₀
    change Tendsto _ _ _ at h
    rwa [L.left_inv x L.mem] at h
  apply eventually_nhdsWithin_iff.mp
  filter_upwards [self_mem_nhdsWithin, ht.eventually hK] with y hy hyK
  obtain ⟨hm, he⟩ := L.recover_spec hy
  change L.recover y ∈ A at hm
  rw [hA] at hm
  obtain ⟨u, _, hu⟩ := hm
  obtain ⟨B, hB, hu'⟩ := mem_iUnion₂.mp (hT (show P u ∈ K from hu.symm ▸ hyK))
  have hr : L.coord (P u) ∈ B.B.f '' B.K := by
    change u ∈ (L.coord ∘ P) ⁻¹' (B.B.f '' B.K)
    exact interior_subset hu'
  rw [hu, he] at hr
  exact ⟨⟨B, hB⟩, hr⟩

include hs hQ hI hN in
theorem compact_embedded_hodgeImage (hk : M.ClassicallyCompact) (L : EmbeddingChart x k)
    (hx : x ∈ V.domainPeriodImage hΓ (V.hodgeDomain z) (whole X)) :
    Nonempty (CompactImagePresentation (L.coord '' (V.domainPeriodImage hΓ (V.hodgeDomain z) (whole X) ∩ L.region))
      (L.coord x) (V.data.p (whole X)).toNat) := by
  letI := V.locallyCompactSpace_hodge hs hQ hN
  exact V.compact_embedded_image hs hΓ hQ hI (V.hodgeDomain_locallySaturated hQ hN hs)
    (V.period_mem_hodgeDomain hΓ hs) hk L hx

theorem compact_embedded_periodImage (hl : V.DomainLevel hs z Γ) (hk : M.ClassicallyCompact) (L : EmbeddingChart x k)
    (hx : x ∈ V.domainPeriodImage hΓ (V.hodgeDomain z) (whole X)) :
    Nonempty (CompactImagePresentation (L.coord '' (V.domainPeriodImage hΓ (V.hodgeDomain z) (whole X) ∩ L.region))
      (L.coord x) (V.data.p (whole X)).toNat) := by
  obtain ⟨R⟩ := V.exists_integralPresentation hs hΓ hl
  let E := R.identification.homeo
  let W := R.lattice.variation hs
  let A := V.domainPeriodImage hΓ (V.hodgeDomain z) (whole X)
  let B := W.domainPeriodImage (R.lattice.monodromyGroup_le hs hΓ) (W.hodgeDomain z) (whole X)
  have hB : E '' A = B := R.periodImage_eq hΓ (whole X)
  obtain ⟨y, rfl⟩ := E.symm.surjective x
  let L' := R.acts.symm.pullbackChart (x := y) L
  have hy : y ∈ B := hB ▸ ⟨E.symm y, hx, E.apply_symm_apply y⟩
  have hS : L'.coord '' (B ∩ L'.region) = L.coord '' (A ∩ L.region) := by
    change (L.coord ∘ E.symm) '' (B ∩ E.symm ⁻¹' L.region) = _
    rw [← hB]
    apply Subset.antisymm
    · rintro _ ⟨z, ⟨⟨a, ha, rfl⟩, ht⟩, rfl⟩
      simp only [mem_preimage, Function.comp_apply, E.symm_apply_apply] at ht ⊢
      exact ⟨a, ⟨ha, ht⟩, rfl⟩
    · rintro _ ⟨a, ⟨ha, ht⟩, rfl⟩
      refine ⟨E a, ⟨⟨a, ha, rfl⟩, ?_⟩, ?_⟩
      · simpa only [mem_preimage, E.symm_apply_apply] using ht
      · exact congrArg L.coord (E.symm_apply_apply a)
  have H := W.compact_embedded_hodgeImage hs (R.lattice.monodromyGroup_le hs hΓ)
    R.isometry R.integral R.normalizes hk L' hy
  change Nonempty (CompactImagePresentation (L'.coord '' (B ∩ L'.region)) (L.coord (E.symm y))
    ((R.lattice.variation hs).data.p (whole X)).toNat) at H
  rwa [hS, R.lattice.data_eq hs] at H

end ZilberPink.Coordinates.Variation
