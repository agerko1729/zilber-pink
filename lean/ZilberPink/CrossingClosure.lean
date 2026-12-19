import ZilberPink.CrossingCompact

/-!
# Analytic image closure and closed pullbacks of compact analytic sets
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set DomainQuotient ComplexGerms
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r k d : ℕ}
    {M : ProjectiveModel X n} {U : Set X} [IrreducibleSpace U] {ho : IsOpen U}
    (V : Variation (M.restrictOpen ho) r) (hs : (M.restrictOpen ho).Smooth)
    {z : U} {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ)

namespace PartialPeriodExtension

variable {V hs hΓ} (E : V.PartialPeriodExtension hs hΓ)
    (hl : V.DomainLevel hs z Γ) (ht : M.Smooth)
    {b : DomainQuotient Γ (V.hodgeDomain z)} (L : EmbeddingChart b k)

variable (hk : M.ClassicallyCompact) {A : Set (DomainQuotient Γ (V.hodgeDomain z))}

include E hl ht hk in
theorem analyticPeriodClosure : V.AnalyticPeriodClosure hΓ := by
  unfold AnalyticPeriodClosure
  rw [E.image_closure_eq hl hk]
  letI := M.compactSpace_points_iff.mpr hk
  letI := V.t2Space_domain hs hΓ hl
  let A := E.g '' E.B
  have hc : IsClosed A := by rw [show A = _ from (E.image_closure_eq hl hk).symm]; exact isClosed_closure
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
theorem analytic_preimage (ha : AnalyticSubset A) (hk : IsCompact A) :
    M.PlotAnalyticSet (M.point ⁻¹' (E.B ∩ E.g ⁻¹' A)) := by
  intro d f hf
  let q := E.g ∘ M.point ∘ f
  by_cases h : M.point (f 0) ∈ E.B ∩ E.g ⁻¹' A
  · have hq : ContinuousAt q 0 := (E.continuous _ h.1).comp_of_eq hf.continuousAt_point rfl
    obtain ⟨k,⟨L⟩⟩ := V.exists_domainEmbeddingChart hs hΓ hl (q 0)
    have he := V.zerosAt_embeddingChart_image hs hΓ hl L L.mem ha h.2
    have hF : AnalyticAt ℂ (L.coord ∘ q) 0 := (E.germAnalytic hl ht L h.1 L.mem).plot hf
    apply (he.preimage hF rfl).congr
    filter_upwards [hq.tendsto.eventually (L.isOpen.mem_nhds L.mem),
      hf.continuousAt_point.eventually (E.isOpen.eventually_mem h.1)] with t ht hB
    change L.coord (q t) ∈ L.coord '' (A ∩ L.region) ↔ M.point (f t) ∈ E.B ∧ q t ∈ A
    exact ⟨fun ⟨y,hy,he⟩ => ⟨hB,L.injective hy.2 ht he ▸ hy.1⟩,fun h => ⟨_,⟨h.2,ht⟩,rfl⟩⟩
  · apply ZerosAt.empty.congr
    filter_upwards [hf.continuousAt_point.eventually ((E.closed A hk).isOpen_compl.eventually_mem h)] with t ht
    exact iff_of_false (fun h => h) ht

include E hl ht hk in
theorem isClosed_preimage (ha : AnalyticSubset A) (hA : IsCompact A) :
    IsClosed ((V.hodgePeriodMap hΓ hs ∘ (M.restrictOpen ho).point) ⁻¹' A) := by
  have hc : IsClosed (M.point ⁻¹' (E.B ∩ E.g ⁻¹' A)) :=
    ProjectiveModel.PlotAnalyticSet.isClosed_of_projective (E.analytic_preimage hl ht ha hA) hk.projective ht.2
  have he : (V.hodgePeriodMap hΓ hs ∘ (M.restrictOpen ho).point) ⁻¹' A =
      (Subtype.val : U → X) ⁻¹' (M.point ⁻¹' (E.B ∩ E.g ⁻¹' A)) := by
    ext t
    change _ ↔ M.point t.val ∈ E.B ∧ E.g (M.point t.val) ∈ A
    rw [E.agrees_on,and_iff_right (show M.point t.val ∈ E.B from E.subset t.property)]
    rfl
  rw [he]
  exact hc.preimage continuous_subtype_val

end PartialPeriodExtension
end ZilberPink.Coordinates.Variation
