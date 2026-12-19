import ZilberPink.EmbeddedAnalytic
import ZilberPink.CompactEmbeddedPeriods
import ZilberPink.ProjectiveAnalytic
import ZilberPink.CompactProjective

/-!
# Pullback of local equations from the period domain quotient

The original rational level may have stabilizers. A closed
subset with equations in flag parameters has analytic pullback
on a smooth base. On a compact base Chow gives Zariski closedness.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter ComplexGerms DomainQuotient
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n k r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) {z : X} {Γ : Subgroup (RationalChange r)}
    (hΓ : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel hs z Γ)
    {A : Set (DomainQuotient Γ (V.hodgeDomain z))}

include hl

theorem germAnalytic_of_domainHolomorphic {u : X} {f : DomainQuotient Γ (V.hodgeDomain z) → Vec k}
    (hf : Holomorphic univ (V.hodgePeriodMap hΓ hs (M.point u)) f) :
    M.GermAnalytic (f ∘ V.hodgePeriodMap hΓ hs ∘ M.point) u := by
  obtain ⟨R⟩ := V.exists_integralPresentation hs hΓ hl
  let W := R.lattice.variation hs
  let hΓ' := R.lattice.monodromyGroup_le hs hΓ
  let E := R.identification.homeo
  have he (y : M.Points) : E.symm (W.hodgePeriodMap hΓ' hs y) = V.hodgePeriodMap hΓ hs y :=
    (congrArg E.symm (R.periodMap_eq hΓ y).symm).trans (E.symm_apply_apply _)
  have hh : Holomorphic univ (W.hodgePeriodMap hΓ' hs (M.point u)) (f ∘ E.symm) :=
    R.acts.symm.pullback (fun _ _ => mem_univ _) (he _) hf
  have heq : (f ∘ E.symm) ∘ W.hodgePeriodMap hΓ' hs ∘ M.point = f ∘ V.hodgePeriodMap hΓ hs ∘ M.point :=
    funext fun t => congrArg f (he (M.point t))
  rw [← heq]
  exact W.germAnalytic_of_hodgeHolomorphic hs hΓ' R.isometry R.integral R.normalizes hh

theorem analytic_domain_preimage (ha : AnalyticSubset A) :
    M.PlotAnalyticSet ((V.hodgePeriodMap hΓ hs ∘ M.point) ⁻¹' A) := by
  intro d f hf
  let q := V.hodgePeriodMap hΓ hs ∘ M.point ∘ f
  have hq : ContinuousAt q 0 := (V.continuous_hodgePeriodMap hΓ hs).continuousAt.comp hf.continuousAt_point
  change ZerosAt (q ⁻¹' A) 0
  by_cases h : q 0 ∈ A
  · obtain ⟨k, ⟨L⟩⟩ := V.exists_domainEmbeddingChart hs hΓ hl (q 0)
    have he := V.zerosAt_embeddingChart_image hs hΓ hl L L.mem ha h
    have hF : AnalyticAt ℂ (L.coord ∘ q) 0 :=
      (V.germAnalytic_of_domainHolomorphic hs hΓ hl (L.holomorphic _ L.mem)).plot hf
    apply (he.preimage hF rfl).congr
    filter_upwards [hq.tendsto.eventually (L.isOpen.mem_nhds L.mem)] with t ht
    change L.coord (q t) ∈ L.coord '' (A ∩ L.region) ↔ q t ∈ A
    exact ⟨fun ⟨y, hy, he⟩ => L.injective hy.2 ht he ▸ hy.1, fun h => ⟨_, ⟨h, ht⟩, rfl⟩⟩
  · apply ZerosAt.empty.congr
    filter_upwards [hq.tendsto.eventually (ha.1.isOpen_compl.mem_nhds h)] with t ht
    exact iff_of_false (fun h => h) ht

theorem isClosed_domain_preimage_compact (hk : M.ClassicallyCompact) (ha : AnalyticSubset A) :
    IsClosed ((V.hodgePeriodMap hΓ hs ∘ M.point) ⁻¹' A) :=
  ProjectiveModel.PlotAnalyticSet.isClosed_of_projective (V.analytic_domain_preimage hs hΓ hl ha) hk.projective hs.2

end ZilberPink.Coordinates.Variation
