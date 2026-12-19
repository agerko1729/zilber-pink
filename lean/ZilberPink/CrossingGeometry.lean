import ZilberPink.CrossingBoundary
import ZilberPink.CrossingCompactValues
import ZilberPink.DivisorGeometryCopies
import ZilberPink.PeriodFactorPullback

/-!
# Period geometry with arbitrary peripheral monodromy

At every domain level the closure and its singular set have local
analytic equations, and the singular set misses some attained
period. Zariski closedness of the two loci in domain geometry can
be tested just at escaping points.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set Tensor DomainQuotient
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r m k : ℕ}
    {M : ProjectiveModel X n} {U : Set X} [IrreducibleSpace U] {ho : IsOpen U}
    (V : Variation (M.restrictOpen ho) r) (hs : (M.restrictOpen ho).Smooth)
    {z : U} {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ)
    (hl : V.DomainLevel hs z Γ) (ht : M.Smooth) (hk : M.ClassicallyCompact) (hb : M.CoordinateBoundary U)

include hl hb in
theorem escapeEquations_iff_level {w : U} {Λ : Subgroup (RationalChange r)}
    (hΛ : V.monodromyGroup w ≤ Λ) (hl' : V.DomainLevel hs w Λ) (S : Set U) :
    V.EscapeEquations hs hΓ S ↔ V.EscapeEquations hs hΛ S := by
  unfold EscapeEquations
  simp only [V.cluster_iff_boundary hs hΓ hl hΛ hl' hb]

include hs hl ht hk hb

theorem analyticPeriodClosure_of_crossing : V.AnalyticPeriodClosure hΓ := by
  obtain ⟨E⟩ := V.exists_partialPeriodExtension hs hΓ hl hb
  exact E.analyticPeriodClosure hl ht hk

theorem singular_proper_of_crossing : V.chosenPeriodMap hΓ ⁻¹' V.hodgeSingular hΓ ≠ univ :=
  V.domainSingular_preimage_ne_univ_of_analytic hs hΓ hl (V.analyticPeriodClosure_of_crossing hs hΓ hl ht hk hb).1

theorem isClosed_domain_fiber_of_crossing (b : FlagQuotient V.label Γ) :
    IsClosed (V.chosenPeriodMap hΓ ⁻¹' {b}) := by
  obtain ⟨E⟩ := V.exists_partialPeriodExtension hs hΓ hl hb
  exact E.isClosed_domain_fiber hl ht hk b

theorem isClosed_preimage_of_crossing {A K : Set (DomainQuotient Γ (V.hodgeDomain z))}
    (ha : AnalyticSubset A) (hc : IsCompact K) (hw : A ∩ range (V.hodgePeriodMap hΓ hs) ⊆ K) :
    IsClosed ((V.hodgePeriodMap hΓ hs ∘ (M.restrictOpen ho).point) ⁻¹' A) := by
  obtain ⟨E⟩ := V.exists_partialPeriodExtension hs hΓ hl hb
  exact E.isClosed_preimage_of_compact_values hl ht hk ha hc hw

theorem isClosed_orbitLocus_iff_escape (i : U) {v : Word r m k → ℂ} (hv : IntegralVec v) :
    IsClosed (V.orbitLocus i v) ↔ V.EscapeEquations hs hΓ (V.orbitLocus i v) := by
  have hm := V.monodromy_domainLevel hs z
  obtain ⟨E⟩ := V.exists_partialPeriodExtension hs le_rfl hm hb
  have hq : ∀ e ∈ V.monodromyGroup z, ∀ u t, pairing (V.Q z) (e.l.mulVec u) (e.l.mulVec t) = pairing (V.Q z) u t := by
    rintro _ ⟨γ,rfl⟩
    exact V.transportChange_isometry γ
  have hi : ∀ e ∈ V.monodromyGroup z, e.integral := by
    rintro _ ⟨γ,rfl⟩
    exact V.transportChange_integral γ
  rw [V.escapeEquations_iff_level hs hΓ hl hb le_rfl hm,← V.preimage_copyLocus hs le_rfl hq hi i v]
  exact E.isClosed_preimage_iff_escape hm ht hk (V.analytic_copyLocus hs le_rfl hm hq hi i v hv)

theorem closedTransported_iff_escape :
    V.ClosedTransported ↔ ∀ i x, x ∈ V.patch i → V.EscapeEquations hs hΓ (V.transported i (V.markedGroup i x)) := by
  refine ⟨fun h i x hx => V.escapeEquations_of_isClosed hs hΓ (h i x hx),fun h i x hx => ?_⟩
  obtain ⟨D⟩ := exists_lineDetector (V.markedGroup_rational hx)
  have he : V.EscapeEquations hs hΓ (V.transported i (V.markedGroup i x)) := h i x hx
  rw [V.transported_eq_orbitLocus hx D] at he ⊢
  exact (V.isClosed_orbitLocus_iff_escape hs hΓ hl ht hk hb i D.integral).mpr he

theorem domainGeometry_iff_escape : V.DomainGeometry hΓ ↔
    (∀ i x, x ∈ V.patch i →
      V.EscapeEquations hs hΓ (V.transported i (V.markedGroup i x))) ∧
    V.EscapeEquations hs hΓ (V.chosenPeriodMap hΓ ⁻¹' V.hodgeSingular hΓ) := by
  obtain ⟨E⟩ := V.exists_partialPeriodExtension hs hΓ hl hb
  rw [DomainGeometry,and_iff_left (V.singular_proper_of_crossing hs hΓ hl ht hk hb),
    V.closedTransported_iff_escape hs hΓ hl ht hk hb,E.singular_preimage_iff_escape hl ht hk]

end ZilberPink.Coordinates.Variation
