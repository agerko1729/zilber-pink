import ZilberPink.DivisorGeometryPeriod

/-!
# Compact presentations of the extended image
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set DomainQuotient Module
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r k d : ℕ}
    {M : ProjectiveModel X n} {U : Set X} [IrreducibleSpace U] {ho : IsOpen U}
    (V : Variation (M.restrictOpen ho) r) (hs : (M.restrictOpen ho).Smooth)
    {z : U} {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ)


namespace ContinuousPeriodExtension

variable {V hs hΓ} (E : V.ContinuousPeriodExtension hs hΓ)
    (hl : V.DomainLevel hs z Γ) (ht : M.Smooth)
    {b : DomainQuotient Γ (V.hodgeDomain z)} (L : EmbeddingChart b k)

include hl ht in
private theorem piece {u : X} (hu : E.map (M.point u) ∈ L.region) {S : Set (Vec k)}
    (hm : M.Near u (fun y => L.coord (E.map (M.point y)) ∈ S)) :
    ∃ B : CompactPiece S (V.data.p (whole U)).toNat, M.Near u (fun y => L.coord (E.map (M.point y)) ∈ B.B.f '' B.K) := by
  let F := L.coord ∘ E.map ∘ M.point
  obtain ⟨A⟩ := ht.2.exists_local_plot u
  have ha := (A.center.symm ▸ E.germAnalytic hl ht L hu).plot A.plot
  obtain ⟨hr,hfreq⟩ := E.local_ranks hl ht L hu A
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp (ha.eventually_analyticAt.and
    (hr.and (A.plot.eventually_of_near (A.center.symm ▸ hm))))
  let B : AnalyticImageMap k (V.data.p (whole U)).toNat :=
    ⟨_, F ∘ A.g, Metric.ball 0 ε, Metric.isOpen_ball, fun _ h => (he h).1, fun _ h => (he h).2.1⟩
  have hu : B.U ∈ 𝓝 (0 : Vec B.d) := Metric.ball_mem_nhds _ hε
  obtain ⟨K, h₀, hsub, hK⟩ := LocallyCompactSpace.local_compact_nhds _ _ hu
  obtain ⟨v, hv, hvU⟩ := (hfreq.and_eventually hu).exists
  have hd := (isOpen_dense_derivative_rank B.isOpen (convex_ball _ _).isPreconnected B.analytic ⟨v, hvU, hv⟩).2
  have hfull (t : Vec B.d) (ht : t ∈ B.U) :
      ∃ᶠ y in 𝓝 t, finrank ℂ (fderiv ℂ B.f y).toLinearMap.range = (V.data.p (whole U)).toNat := by
    have hf := mem_closure_iff_frequently.mp (hd ⟨t, ht⟩)
    intro hn
    obtain ⟨s, hs, hn⟩ := (hf.and_eventually ((continuous_subtype_val.tendsto ⟨t, ht⟩).eventually hn)).exists
    exact hn ((B.rank_le _ s.property).antisymm hs)
  refine ⟨⟨B, K, hK, hsub, fun _ h => (he h).2.2, hfull⟩, A.near_of_eventually ?_⟩
  exact Eventually.mono h₀ fun t ht => ⟨t, ht, rfl⟩

include hl ht in
theorem presentation (hk : M.ClassicallyCompact) (hx : b ∈ range E.map) :
    Nonempty (CompactImagePresentation (L.coord '' (range E.map ∩ L.region))
      (L.coord b) (V.data.p (whole U)).toNat) := by
  classical
  letI := M.compactSpace_points_iff.mpr hk
  letI := V.t2Space_domain hs hΓ hl
  letI := V.locallyCompactSpace_domain hs hΓ hl
  let P := E.map
  let A := range P
  let S := L.coord '' (A ∩ L.region)
  have hc := P.continuous
  have hA : A = P '' univ := image_univ.symm
  have hm (u : X) (hu : P (M.point u) ∈ L.region) : L.coord (P (M.point u)) ∈ S :=
    ⟨P (M.point u),⟨mem_range_self _,hu⟩,rfl⟩
  let I := CompactPiece S (V.data.p (whole U)).toNat
  let W := fun B : I => interior ((L.coord ∘ P) ⁻¹' (B.B.f '' B.K))
  obtain ⟨K, hK, hsub, hk⟩ := LocallyCompactSpace.local_compact_nhds b _ (L.isOpen.mem_nhds L.mem)
  have hcov : P ⁻¹' K ⊆ ⋃ B, W B := by
    intro u hu
    have hu' := E.near_region L (y := M.value u) (hsub hu)
    obtain ⟨B,hB⟩ := E.piece hl ht L (u := M.value u) (hsub hu) (hu'.mono hm)
    exact mem_iUnion.mpr ⟨B, mem_interior_iff_mem_nhds.mpr ((M.eventually_point_iff _ _).mpr hB)⟩
  obtain ⟨T, hT⟩ := (hk.isClosed.preimage hc).isCompact.elim_finite_subcover W (fun _ => isOpen_interior) hcov
  refine ⟨⟨↥T, inferInstance, fun i => i.val.B, fun i => i.val.K, fun i => i.val.compact,
    fun i => i.val.subset, fun i => i.val.maps, ?_, fun i => i.val.full⟩⟩
  have h₀ : L.coord b ∈ S := ⟨b, ⟨hx, L.mem⟩, rfl⟩
  have ht : Tendsto L.recover (𝓝[S] (L.coord b)) (𝓝 b) := by
    have h := L.continuous_recover.mono (image_mono inter_subset_right) _ h₀
    change Tendsto _ _ _ at h
    rwa [L.left_inv b L.mem] at h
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

end ContinuousPeriodExtension
end ZilberPink.Coordinates.Variation
