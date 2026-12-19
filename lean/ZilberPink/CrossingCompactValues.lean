import ZilberPink.CrossingEscape
import ZilberPink.ACKCompact

/-!
# Algebraicity over relatively compact sets of periods

A closed analytic subset of the generic domain quotient need
only be bounded by a compact set at the periods actually
attained on the original base.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set ProjectiveModel DomainQuotient ComplexGerms
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {U : Set X} [IrreducibleSpace U] {ho : IsOpen U}
    (V : Variation (M.restrictOpen ho) r) (hs : (M.restrictOpen ho).Smooth)
    {z : U} {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ)

theorem escapeEquations_of_compact_values {S : Set U}
    {K : Set (DomainQuotient Γ (V.hodgeDomain z))} (hc : IsCompact K)
    (hw : MapsTo (V.hodgePeriodMap hΓ hs ∘ (M.restrictOpen ho).point) S K) :
    V.EscapeEquations hs hΓ S := by
  intro d f hf h
  have ht : ∀ᶠ x in 𝓝[M.value ⁻¹' U] (M.point (f 0)), V.openPeriods hs hΓ x ∉ K := by
    by_contra hn
    obtain ⟨b,_,hb⟩ := hc.exists_mapClusterPt_of_frequently hn
    exact h ⟨b,hb⟩
  have hu : ZerosAt (f ⁻¹' Uᶜ) 0 := (M.chartAnalyticSet_of_isClosed ho.isClosed_compl).plot_analytic hf
  apply hu.congr
  filter_upwards [hf.continuousAt_point.tendsto.eventually (eventually_nhdsWithin_iff.mp ht)] with t ht
  change f t ∉ U ↔ ∀ hu : f t ∈ U, ⟨f t,hu⟩ ∈ S
  refine ⟨fun h hu => (h hu).elim,fun h hu => ht hu ?_⟩
  change V.hodgePeriodMap hΓ hs ((M.restrictOpen ho).point (openValue U (f t))) ∈ K
  rw [openValue_eq (⟨f t,hu⟩ : U)]
  exact hw (h hu)

namespace PartialPeriodExtension

variable [IrreducibleSpace X] {V hs hΓ} (E : V.PartialPeriodExtension hs hΓ)
    (hl : V.DomainLevel hs z Γ) (ht : M.Smooth) (hk : M.ClassicallyCompact)
    {A K : Set (DomainQuotient Γ (V.hodgeDomain z))}

include E hl ht hk

theorem isClosed_preimage_of_compact_values (ha : AnalyticSubset A) (hc : IsCompact K)
    (hw : A ∩ range (V.hodgePeriodMap hΓ hs) ⊆ K) :
    IsClosed ((V.hodgePeriodMap hΓ hs ∘ (M.restrictOpen ho).point) ⁻¹' A) :=
  (E.isClosed_preimage_iff_escape hl ht hk ha).mpr
    (V.escapeEquations_of_compact_values hs hΓ hc (fun _ hx => hw ⟨hx,mem_range_self _⟩))

theorem isClosed_domain_fiber (b : FlagQuotient V.label Γ) :
    IsClosed (V.chosenPeriodMap hΓ ⁻¹' {b}) := by
  by_cases he : b ∈ range (V.chosenPeriodMap hΓ)
  · obtain ⟨x,rfl⟩ := he
    let a := V.hodgePeriodMap hΓ hs ((M.restrictOpen ho).point x)
    have h : V.chosenPeriodMap hΓ ⁻¹' {V.chosenPeriodMap hΓ x} =
        (V.hodgePeriodMap hΓ hs ∘ (M.restrictOpen ho).point) ⁻¹' {a} := by
      ext y
      exact (V.hodgePeriodMap_eq_iff hs hΓ y x).symm
    rw [h]
    exact E.isClosed_preimage hl ht hk (V.analytic_domain_singleton hs hΓ hl a) isCompact_singleton
  rw [show V.chosenPeriodMap hΓ ⁻¹' {b} = ∅ from subset_empty_iff.mp fun y hy => (he ⟨y,hy⟩).elim]
  exact isClosed_empty

theorem singular_preimage_iff_escape :
    IsClosed (V.chosenPeriodMap hΓ ⁻¹' V.hodgeSingular hΓ) ↔
      V.EscapeEquations hs hΓ (V.chosenPeriodMap hΓ ⁻¹' V.hodgeSingular hΓ) := by
  rw [V.domainSingular_preimage_eq hs hΓ]
  exact E.isClosed_preimage_iff_escape hl ht hk (E.analyticPeriodClosure hl ht hk).2

end PartialPeriodExtension
end ZilberPink.Coordinates.Variation
