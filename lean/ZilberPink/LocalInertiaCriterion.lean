import ZilberPink.LocalInertiaProper

/-!
# Properness on the original open base

With a coordinate boundary, the original period map is
proper precisely when no omitted point has finite local
monodromy.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter ProjectiveModel
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {U : Set X} [IrreducibleSpace U] {ho : IsOpen U} (V : Variation (M.restrictOpen ho) r)
    (hs : (M.restrictOpen ho).Smooth) {z : U} {Γ : Subgroup (RationalChange r)}
    (hΓ : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel hs z Γ)

namespace PartialPeriodExtension

variable {V hs hΓ} (E : V.PartialPeriodExtension hs hΓ)

omit [IrreducibleSpace X] in
private theorem image_preimage (K : Set (DomainQuotient Γ (V.hodgeDomain z))) :
    (M.sameCoordinates_restrictOpen ho).regular.onPoints '' (V.hodgePeriodMap hΓ hs ⁻¹' K) =
      M.value ⁻¹' U ∩ E.g ⁻¹' K := by
  ext x
  constructor
  · rintro ⟨t,ht,rfl⟩
    let y := (M.restrictOpen ho).value t
    refine ⟨y.property,?_⟩
    change E.g (M.point y.val) ∈ K
    rw [E.agrees_on]
    exact ht
  rintro ⟨hx,h⟩
  let t : U := ⟨M.value x,hx⟩
  refine ⟨(M.restrictOpen ho).point t,?_,rfl⟩
  change V.hodgePeriodMap hΓ hs ((M.restrictOpen ho).point t) ∈ K
  rw [← E.agrees_on t]
  exact h

include hl in
theorem proper_iff_domain (hk : M.ClassicallyCompact) :
    IsProperMap (V.hodgePeriodMap hΓ hs) ↔ E.B ⊆ M.value ⁻¹' U := by
  letI := V.t2Space_domain hs hΓ hl
  letI := V.locallyCompactSpace_domain hs hΓ hl
  letI := M.compactSpace_points_iff.mpr hk
  let f := (M.sameCoordinates_restrictOpen ho).regular.onPoints
  constructor
  · intro h x hx
    obtain ⟨K,hK,_,hc⟩ := LocallyCompactSpace.local_compact_nhds (E.g x) _ univ_mem
    have he : IsClosed (M.value ⁻¹' U ∩ E.g ⁻¹' K) := by
      rw [← E.image_preimage K]
      exact ((h.isCompact_preimage hc).image f.continuous).isClosed
    have hd := HorizontalExtension.dense_points M ho (nonempty_coe_sort.mp inferInstance)
    have hm := (mem_closure_iff_frequently.mp (hd x)).and_eventually ((E.continuous x hx).eventually hK)
    exact (he.closure_subset_iff.mpr Subset.rfl (mem_closure_iff_frequently.mpr hm)).1
  intro h
  have he := Subset.antisymm h E.subset
  refine isProperMap_iff_isCompact_preimage.mpr ⟨V.continuous_hodgePeriodMap hΓ hs,fun K hK => ?_⟩
  rw [(M.sameCoordinates_restrictOpen ho).isEmbedding_points.isInducing.isCompact_iff,E.image_preimage K]
  have h := (E.closed K hK).isCompact
  rwa [he] at h

end PartialPeriodExtension

include hl in
theorem proper_iff_infinite_monodromy (hk : M.ClassicallyCompact) (hb : M.CoordinateBoundary U) :
    IsProperMap (V.hodgePeriodMap hΓ hs) ↔ ∀ x ∉ U, ¬ V.FiniteMonodromyAt x := by
  obtain ⟨E⟩ := V.exists_partialPeriodExtension hs hΓ hl hb
  rw [E.proper_iff_domain hl hk]
  exact ⟨fun h x hx he => hx (h ((E.mem_iff_finiteMonodromyAt hl hb x).mpr he)),fun h x hx =>
    Classical.byContradiction fun hu => h (M.value x) hu ((E.mem_iff_finiteMonodromyAt hl hb (M.value x)).mp hx)⟩

end ZilberPink.Coordinates.Variation
