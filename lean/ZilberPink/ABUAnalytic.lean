import ZilberPink.ABUPresentation
import ZilberPink.ABPBoundary
import ZilberPink.BoundaryAlgebraicity

/-!
# Analytic period closures with compact sets of lifts

Properness of the whole period map is one sufficient condition.
A dominant smooth pullback of a variation with compact lifts also
inherits the local equations for the closure and its singular set.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter DomainQuotient ComplexGerms

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) {z : X} {Γ : Subgroup (RationalChange r)}
    (hΓ : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel hs z Γ)

include hl

theorem analyticPeriodClosure_of_compactLifts (h : CompactLifts (V.hodgePeriodMap hΓ hs)) :
    V.AnalyticPeriodClosure hΓ := by
  have hc := V.isClosed_domainPeriodImage_of_compactLifts hs hΓ hl h
  unfold AnalyticPeriodClosure
  rw [hc.closure_eq]
  let A := V.domainPeriodImage hΓ (V.hodgeDomain z) (whole X)
  constructor
  · refine ⟨hc, fun C hC _ L => ?_⟩
    obtain ⟨m, ⟨B⟩⟩ := V.exists_domainEmbeddingChart hs hΓ hl (project C)
    obtain ⟨P⟩ := V.embedded_periodImage_of_compactLifts hs hΓ hl h B hC
    exact (V.embeddingChart_zerosAt_iff hs hΓ hl B L B.mem _).mp (P.zerosAt ⟨_, ⟨hC, B.mem⟩, rfl⟩)
  · refine ⟨V.isClosed_domain_singular hs hΓ hl hc, fun C hC _ L => ?_⟩
    obtain ⟨m, ⟨B⟩⟩ := V.exists_domainEmbeddingChart hs hΓ hl (project C)
    obtain ⟨P⟩ := V.embedded_periodImage_of_compactLifts hs hΓ hl h B hC.1
    apply (V.embeddingChart_zerosAt_iff hs hΓ hl B L B.mem _).mp
    change ZerosAt (B.coord '' ({y ∈ A | ¬ ∃ k, Regular A y k} ∩ B.region)) _
    rw [B.image_irregular]
    exact P.singular_any_zerosAt ⟨_, ⟨hC.1, B.mem⟩, rfl⟩

theorem analyticPeriodClosure_of_proper (h : IsProperMap (V.hodgePeriodMap hΓ hs)) :
    V.AnalyticPeriodClosure hΓ := by
  letI := V.locallyCompactSpace_domain hs hΓ hl
  exact V.analyticPeriodClosure_of_compactLifts hs hΓ hl (CompactLifts.of_proper h)

theorem domainGeometry_of_proper_of_compact_singular (h : IsProperMap (V.hodgePeriodMap hΓ hs))
    (ht : V.ClosedTransported)
    (hc : let A := closure (V.domainPeriodImage hΓ (V.hodgeDomain z) (whole X))
      IsCompact {y ∈ A | ¬ ∃ k, Regular A y k}) : V.DomainGeometry hΓ := by
  have ha := V.analyticPeriodClosure_of_proper hs hΓ hl h
  refine ⟨ht, ?_, V.domainSingular_preimage_ne_univ_of_analytic hs hΓ hl ha.1⟩
  rw [V.domainSingular_preimage_eq hs hΓ]
  apply ProjectiveModel.PlotAnalyticSet.isClosed_of_isCompact (V.analytic_domain_preimage hs hΓ hl ha.2) hs.2
  exact h.isCompact_preimage hc

omit hl in
theorem analyticPeriodClosure_pullback_of_compactLifts {T : Type} [TopologicalSpace T] [IrreducibleSpace T]
    {m : ℕ} {N : ProjectiveModel T m} {f : T → X} (hf : N.RegularInCharts M f) (ht : N.Smooth)
    (hd : DenseRange f) {t : T} (hΓ : V.monodromyGroup (f t) ≤ Γ)
    (hΓ' : (V.pullback hf).monodromyGroup t ≤ Γ) (hl : (V.pullback hf).DomainLevel ht t Γ)
    (h : CompactLifts (V.hodgePeriodMap hΓ hs)) : (V.pullback hf).AnalyticPeriodClosure hΓ' :=
  (V.analyticPeriodClosure_iff_pullback hs hf ht hd hΓ hΓ').mp
    (V.analyticPeriodClosure_of_compactLifts hs hΓ ((V.pullback_domainLevel_iff hf hs ht hd t Γ).mp hl) h)

end ZilberPink.Coordinates.Variation
