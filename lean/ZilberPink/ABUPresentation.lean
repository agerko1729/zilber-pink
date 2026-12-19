import ZilberPink.ABULifts
import ZilberPink.DomainPullback

/-!
# Embedded period germs using compact sets of lifts

Work in the original domain quotient, using an integral presentation
to compare its fibers with those of a locally marked flag.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter DomainQuotient
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n k r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) {z : X} {Γ : Subgroup (RationalChange r)}
    (hΓ : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel hs z Γ)
    {x : DomainQuotient Γ (V.hodgeDomain z)}

theorem domainPeriodImage_whole_eq_range :
    V.domainPeriodImage hΓ (V.hodgeDomain z) (whole X) = range (V.hodgePeriodMap hΓ hs) :=
  (V.hodgePeriodImage_eq hΓ hs (whole X)).trans image_univ

include hl in
theorem isClosed_domainPeriodImage_of_compactLifts (h : CompactLifts (V.hodgePeriodMap hΓ hs)) :
    IsClosed (V.domainPeriodImage hΓ (V.hodgeDomain z) (whole X)) := by
  letI := V.t2Space_domain hs hΓ hl
  rw [V.domainPeriodImage_whole_eq_range hs hΓ]
  exact h.isClosed_range (V.continuous_hodgePeriodMap hΓ hs)

include hl in
theorem embedded_periodImage_of_compactLifts (h : CompactLifts (V.hodgePeriodMap hΓ hs))
    (L : EmbeddingChart x k) (hx : x ∈ V.domainPeriodImage hΓ (V.hodgeDomain z) (whole X)) :
    Nonempty (CompactImagePresentation (L.coord '' (V.domainPeriodImage hΓ (V.hodgeDomain z) (whole X) ∩ L.region))
      (L.coord x) (V.data.p (whole X)).toNat) := by
  classical
  letI := V.t2Space_domain hs hΓ hl
  letI := V.locallyCompactSpace_domain hs hΓ hl
  obtain ⟨R⟩ := V.exists_integralPresentation hs hΓ hl
  let W := R.lattice.variation hs
  let hΓ' := R.lattice.monodromyGroup_le hs hΓ
  let A := V.domainPeriodImage hΓ (V.hodgeDomain z) (whole X)
  let S := L.coord '' (A ∩ L.region)
  let P := V.hodgePeriodMap hΓ hs
  let F := L.coord ∘ P ∘ M.point
  let U := (P ∘ M.point) ⁻¹' L.region
  have hc : Continuous P := V.continuous_hodgePeriodMap hΓ hs
  have hA : A = range P := V.domainPeriodImage_whole_eq_range hs hΓ
  have heq (u t : M.Points) : P t = P u ↔ W.hodgePeriodMap hΓ' hs t = W.hodgePeriodMap hΓ' hs u := by
    rw [← R.periodMap_eq hΓ, ← R.periodMap_eq hΓ]
    exact R.identification.homeo.injective.eq_iff.symm
  have ho (u : X) (hu : u ∈ U) : M.Near u (· ∈ U) :=
    (M.eventually_point_iff u (fun y => P y ∈ L.region)).mp ((hc.tendsto _).eventually (L.isOpen.mem_nhds hu))
  have hn (u : X) (hu : u ∈ U) :
      M.GermAnalytic F u ∧ M.Near u (fun t => F t = F u ↔ t ∈ W.flagFiber u u) := by
    refine ⟨V.germAnalytic_of_domainHolomorphic hs hΓ hl (L.holomorphic _ hu), ?_⟩
    refine ((ho u hu).and (W.near_polarizedPeriod_eq_iff hΓ' R.isometry R.integral hs (W.covers u))).mono fun t ht => ?_
    have he : F t = F u ↔ P (M.point t) = P (M.point u) :=
      ⟨L.injective ht.1 hu, congrArg L.coord⟩
    exact he.trans ((heq _ _).trans (Subtype.ext_iff.trans ht.2))
  have hm (u : X) (hu : u ∈ U) : F u ∈ S :=
    ⟨P (M.point u), ⟨hA.symm ▸ mem_range_self _, hu⟩, rfl⟩
  have hdata : W.data = V.data := R.lattice.data_eq hs
  rw [← hdata]
  let I := CompactPiece S (W.data.p (whole X)).toNat
  let O := fun B : I => interior ((L.coord ∘ P) ⁻¹' (B.B.f '' B.K))
  obtain ⟨K, hk, hsub, hK⟩ := h.exists_compact_in hc (hA ▸ hx) (L.isOpen.mem_nhds L.mem)
  have hcov : K ⊆ ⋃ B, O B := by
    intro u hu
    have hu' := ho (M.value u) (hsub hu)
    obtain ⟨B, hB⟩ := W.exists_compact_piece hs (hu'.mono hn) (hu'.mono hm)
    exact mem_iUnion.mpr ⟨B, mem_interior_iff_mem_nhds.mpr ((M.eventually_point_iff _ _).mpr hB)⟩
  obtain ⟨T, hT⟩ := hk.elim_finite_subcover O (fun _ => isOpen_interior) hcov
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
  obtain ⟨u, huK, hu⟩ := hyK hm
  change P u = L.recover y at hu
  obtain ⟨B, hB, hu'⟩ := mem_iUnion₂.mp (hT huK)
  have hr : L.coord (P u) ∈ B.B.f '' B.K := by
    change u ∈ (L.coord ∘ P) ⁻¹' (B.B.f '' B.K)
    exact interior_subset hu'
  rw [hu, he] at hr
  exact ⟨⟨B, hB⟩, hr⟩

end ZilberPink.Coordinates.Variation
