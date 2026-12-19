import ZilberPink.ACPClosed
import ZilberPink.ACSPreimage
import ZilberPink.ACLCriterion

/-!
# Algebraic period fibers in period dimension at most one

No compactness of the base is needed. More generally
compact analytic subsets of the chosen domain quotient
have Zariski-closed inverse image.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) {z : X} {Γ : Subgroup (RationalChange r)}
    (hΓ : V.monodromyGroup z ≤ Γ)
    (hl : V.DomainLevel hs z Γ)

include hs hl

theorem isClosed_compact_analytic_preimage_one (hp : V.data.p (whole X) ≤ 1)
    {A : Set (DomainQuotient Γ (V.hodgeDomain z))} (hc : IsCompact A) (ha : DomainQuotient.AnalyticSubset A) :
    IsClosed ((V.hodgePeriodMap hΓ hs ∘ M.point) ⁻¹' A) :=
  ProjectiveModel.PlotPrincipal.isClosed (V.principal_domain_preimage hs hΓ hl hp ha)
    (ha.1.preimage (V.continuous_hodgePeriodMap hΓ hs))
    (fun _ hf hm => V.eventually_mem_compact_analytic_domain hs hΓ hl hc ha zero_lt_one hf hm)

theorem isClosed_domain_fiber_one (hp : V.data.p (whole X) ≤ 1) (b : FlagQuotient V.label Γ) :
    IsClosed (V.chosenPeriodMap hΓ ⁻¹' {b}) := by
  by_cases he : b ∈ range (V.chosenPeriodMap hΓ)
  · obtain ⟨x,rfl⟩ := he
    let a := V.hodgePeriodMap hΓ hs (M.point x)
    have ht : V.chosenPeriodMap hΓ ⁻¹' {V.chosenPeriodMap hΓ x} =
        (V.hodgePeriodMap hΓ hs ∘ M.point) ⁻¹' {a} := by
      ext y
      exact (V.hodgePeriodMap_eq_iff hs hΓ y x).symm
    rw [ht]
    exact V.isClosed_compact_analytic_preimage_one hs hΓ hl hp isCompact_singleton
      (V.analytic_domain_singleton hs hΓ hl a)
  rw [show V.chosenPeriodMap hΓ ⁻¹' {b} = ∅ from subset_empty_iff.mp fun y hy => (he ⟨y,hy⟩).elim]
  exact isClosed_empty

end ZilberPink.Coordinates.Variation
