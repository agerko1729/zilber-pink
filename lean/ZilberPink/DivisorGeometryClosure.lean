import ZilberPink.DivisorGeometryCompact

/-!
# Analytic image closure and closed pullbacks across a boundary
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set DomainQuotient ComplexGerms
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r k d : ℕ}
    {M : ProjectiveModel X n} {U : Set X} [IrreducibleSpace U] {ho : IsOpen U}
    (V : Variation (M.restrictOpen ho) r) (hs : (M.restrictOpen ho).Smooth)
    {z : U} {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ)


namespace ContinuousPeriodExtension

variable {V hs hΓ} (E : V.ContinuousPeriodExtension hs hΓ)
    (hl : V.DomainLevel hs z Γ) (ht : M.Smooth)
    {b : DomainQuotient Γ (V.hodgeDomain z)} (L : EmbeddingChart b k)

variable (hk : M.ClassicallyCompact) {A : Set (DomainQuotient Γ (V.hodgeDomain z))}

include E hl ht hk in
theorem analyticPeriodClosure : V.AnalyticPeriodClosure hΓ := by
  unfold AnalyticPeriodClosure
  rw [E.image_closure_eq hl hk]
  letI := M.compactSpace_points_iff.mpr hk
  letI := V.t2Space_domain hs hΓ hl
  let A := range E.map
  have hc : IsClosed A := (isCompact_range E.map.continuous).isClosed
  constructor
  · refine ⟨hc,fun C hC _ L => ?_⟩
    obtain ⟨m,⟨B⟩⟩ := V.exists_domainEmbeddingChart hs hΓ hl (project C)
    obtain ⟨P⟩ := E.presentation hl ht B hk hC
    exact (V.embeddingChart_zerosAt_iff hs hΓ hl B L B.mem _).mp (P.zerosAt ⟨_,⟨hC,B.mem⟩,rfl⟩)
  refine ⟨V.isClosed_domain_singular hs hΓ hl hc,fun C hC _ L => ?_⟩
  obtain ⟨m,⟨B⟩⟩ := V.exists_domainEmbeddingChart hs hΓ hl (project C)
  obtain ⟨P⟩ := E.presentation hl ht B hk hC.1
  apply (V.embeddingChart_zerosAt_iff hs hΓ hl B L B.mem _).mp
  change ZerosAt (B.coord '' ({y ∈ A | ¬ ∃ k, Regular A y k} ∩ B.region)) _
  rw [B.image_irregular]
  exact P.singular_any_zerosAt ⟨_,⟨hC.1,B.mem⟩,rfl⟩

include hl ht in
theorem analytic_preimage (ha : AnalyticSubset A) :
    M.PlotAnalyticSet ((E.map ∘ M.point) ⁻¹' A) := by
  intro d f hf
  let q := E.map ∘ M.point ∘ f
  have hq : ContinuousAt q 0 := E.map.continuous.continuousAt.comp hf.continuousAt_point
  change ZerosAt (q ⁻¹' A) 0
  by_cases h : q 0 ∈ A
  · obtain ⟨k, ⟨L⟩⟩ := V.exists_domainEmbeddingChart hs hΓ hl (q 0)
    have he := V.zerosAt_embeddingChart_image hs hΓ hl L L.mem ha h
    have hF : AnalyticAt ℂ (L.coord ∘ q) 0 :=
      (E.germAnalytic hl ht L (y := f 0) L.mem).plot hf
    apply (he.preimage hF rfl).congr
    filter_upwards [hq.tendsto.eventually (L.isOpen.mem_nhds L.mem)] with t ht
    change L.coord (q t) ∈ L.coord '' (A ∩ L.region) ↔ q t ∈ A
    exact ⟨fun ⟨y, hy, he⟩ => L.injective hy.2 ht he ▸ hy.1, fun h => ⟨_, ⟨h, ht⟩, rfl⟩⟩
  · apply ZerosAt.empty.congr
    filter_upwards [hq.tendsto.eventually (ha.1.isOpen_compl.mem_nhds h)] with t ht
    exact iff_of_false (fun h => h) ht

include E hl ht hk in
theorem isClosed_preimage (ha : AnalyticSubset A) :
    IsClosed ((V.hodgePeriodMap hΓ hs ∘ (M.restrictOpen ho).point) ⁻¹' A) := by
  have hc : IsClosed ((E.map ∘ M.point) ⁻¹' A) :=
    ProjectiveModel.PlotAnalyticSet.isClosed_of_projective (E.analytic_preimage hl ht ha) hk.projective ht.2
  have he : V.hodgePeriodMap hΓ hs ∘ (M.restrictOpen ho).point = (E.map ∘ M.point) ∘ Subtype.val :=
    funext fun y => (E.agrees y).symm
  rw [he,preimage_comp]
  exact hc.preimage continuous_subtype_val

include E hl ht hk in
theorem singular_preimage :
    IsClosed (V.chosenPeriodMap hΓ ⁻¹' V.hodgeSingular hΓ) ∧ V.chosenPeriodMap hΓ ⁻¹' V.hodgeSingular hΓ ≠ univ := by
  have h := E.analyticPeriodClosure hl ht hk
  refine ⟨?_,V.domainSingular_preimage_ne_univ_of_analytic hs hΓ hl h.1⟩
  rw [V.domainSingular_preimage_eq hs hΓ]
  exact E.isClosed_preimage hl ht hk h.2

end ContinuousPeriodExtension
end ZilberPink.Coordinates.Variation
