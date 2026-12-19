import ZilberPink.ABPSingular
import ZilberPink.ABPGeometry

/-!
# Relative analyticity and boundary tests

When the period-image closure and its singular set are analytic in
the domain quotient, only boundary equations remain to check for
domain geometry. These analytic hypotheses themselves can be
checked on any dominant regular pullback.
-/

namespace ZilberPink.Coordinates.Variation

open Set DomainQuotient

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
    [IrreducibleSpace X] [IrreducibleSpace T] {n m r : ℕ}
    {M : ProjectiveModel X n} {N : ProjectiveModel T m} (V : Variation M r)
    (hs : M.Smooth) {Γ : Subgroup (RationalChange r)}

/-- Relative local equations in the domain for the closure of
the whole period image and for its nonregular points. -/
def AnalyticPeriodClosure {z : X} (hΓ : V.monodromyGroup z ≤ Γ) : Prop :=
  let A := closure (V.domainPeriodImage hΓ (V.hodgeDomain z) (whole X))
  AnalyticSubset A ∧ AnalyticSubset {y ∈ A | ¬ ∃ k, Regular A y k}

include hs in
theorem analyticPeriodClosure_iff_pullback {f : T → X} (hf : N.RegularInCharts M f)
    (ht : N.Smooth) (hd : DenseRange f) {z : T}
    (hΓ : V.monodromyGroup (f z) ≤ Γ) (hΓ' : (V.pullback hf).monodromyGroup z ≤ Γ) :
    V.AnalyticPeriodClosure hΓ ↔ (V.pullback hf).AnalyticPeriodClosure hΓ' := by
  unfold AnalyticPeriodClosure
  rw [V.pullback_hodgeDomain hf hs ht hd z,
    V.pullback_domainPeriodImage_closure hf hs hΓ hΓ' (hf.denseRange_onPoints_of_dense hd)]
  rfl

variable {z : X} (hΓ : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel hs z Γ)

include hl in
theorem analyticPeriodClosure_compact (hk : M.ClassicallyCompact) : V.AnalyticPeriodClosure hΓ := by
  refine ⟨?_,V.analytic_domainSingular_compact hs hΓ hl hk⟩
  rw [(V.isClosed_domainPeriodImage_compact hs hΓ hl hk (whole X)).closure_eq]
  exact V.analytic_domainPeriodImage_compact hs hΓ hl hk

include hl in
theorem analyticPeriodClosure_of_extension (he : V.HasCompactExtension) : V.AnalyticPeriodClosure hΓ := by
  obtain ⟨Y,_,_,l,L,W,g,hg,ht,hk,ho,hi,rfl⟩ := he
  have hd := hg.denseRange_of_points (hg.denseRange_onPoints ho)
  have hΓ' : W.monodromyGroup (g z) ≤ Γ := (W.pullback_monodromyGroup_eq hg ht ho hi z) ▸ hΓ
  apply (W.analyticPeriodClosure_iff_pullback ht hg hs hd hΓ' hΓ).mp
  exact W.analyticPeriodClosure_compact ht hΓ' ((W.pullback_domainLevel_iff hg ht hs hd z Γ).mp hl) hk

include hl in
theorem domainGeometry_iff_boundary (ha : V.AnalyticPeriodClosure hΓ) (P : M.ConePresentation) :
    V.DomainGeometry hΓ ↔
      (∀ i x, x ∈ V.patch i → P.BoundaryEquations (V.transported i (V.markedGroup i x))) ∧
      P.BoundaryEquations (V.chosenPeriodMap hΓ ⁻¹' V.hodgeSingular hΓ) := by
  have hp := V.domainSingular_preimage_ne_univ_of_analytic hs hΓ hl ha.1
  have hh : M.PlotAnalyticSet (V.chosenPeriodMap hΓ ⁻¹' V.hodgeSingular hΓ) := by
    rw [V.domainSingular_preimage_eq hs hΓ]
    exact V.analytic_domain_preimage hs hΓ hl ha.2
  rw [DomainGeometry, and_iff_left hp, V.closedTransported_iff_boundary hs.2 P,
    hh.isClosed_iff_boundary hs.2 P]

end ZilberPink.Coordinates.Variation
