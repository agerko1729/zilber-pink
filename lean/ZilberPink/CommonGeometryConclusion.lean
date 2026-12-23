import ZilberPink.CuspLatticeFull
import ZilberPink.MeasuredPowerCriterion
import ZilberPink.SectorJetPowers

/-!
# Finite atypical union conditional on arithmetic tests and residual geometry
-/

/-!
## The remaining geometric tests after the common-face boundary theorem
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section


namespace Variation
variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
  (V : Variation M r) (hs : M.Smooth) {z : X} {Γ : Subgroup (RationalChange r)}
  (hΓ : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel hs z Γ)

def ResidualBoundaryGeometry : Prop :=
  (¬ V.CommonBoundaryCover → V.DomainGeometry hΓ) ∧
  (V.CommonBoundaryCover → V.data.p (whole X) ≠ V.data.a (whole X) →
    IsClosed (V.chosenPeriodMap hΓ ⁻¹' V.hodgeSingular hΓ))

include hs hl in
theorem domainGeometry_iff_residualBoundary : V.DomainGeometry hΓ ↔ V.ResidualBoundaryGeometry hΓ := by
  constructor
  · exact fun h => ⟨fun _ => h,fun hc _ => (V.domainGeometry_iff_commonBoundary_cover hs hΓ hl hc).mp h⟩
  rintro ⟨h₁,h₂⟩
  by_cases hc : V.CommonBoundaryCover
  · by_cases h : V.data.p (whole X) = V.data.a (whole X)
    · exact V.domainGeometry_commonBoundary_full hs hΓ hl hc h
    exact (V.domainGeometry_iff_commonBoundary_cover hs hΓ hl hc).mpr (h₂ hc h)
  exact h₁ hc

end Variation

end
end ZilberPink.Coordinates

/-! ## Conditional finiteness -/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

def HigherResidualGeometry : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [IrreducibleSpace X] (n : ℕ)
    (M : ProjectiveModel X n) (hs : M.Smooth) (r : ℕ) (V : Variation M r),
    4 ≤ r → 2 ≤ V.data.p (whole X) → 2 ≤ V.data.a (whole X) →
      ¬ V.HasExtendingPullback → ¬ V.HasFiniteBoundaryPullback →
      ∀ (z : X) (Γ : Subgroup (RationalChange r)) (hΓ : V.monodromyGroup z ≤ Γ),
        V.ArithmeticLevel hs z Γ →
        (∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u) →
        (∀ e ∈ Γ, e.integral) → V.ResidualBoundaryGeometry hΓ


theorem higherGeometry_iff_residual :
    HigherPeriodGeometry ↔ HigherResidualGeometry := by
  rw [higherPeriodGeometry_iff_beyond_finite_boundary]
  constructor
  · intro h X _ _ n M hs r V hr hp ha he hb z Γ hΓ hl hQ hi
    exact (V.domainGeometry_iff_residualBoundary hs hΓ hl.domain).mp
      (h X n M hs r V hr hp ha he hb z Γ hΓ hl hQ hi)
  intro h X _ _ n M hs r V hr hp ha he hb z Γ hΓ hl hQ hi
  exact (V.domainGeometry_iff_residualBoundary hs hΓ hl.domain).mpr
    (h X n M hs r V hr hp ha he hb z Γ hΓ hl hQ hi)

theorem arithmeticFiniteness_of_jets_and_residual_geometry
    (h : CurveAndHigherJetTests) (hg : HigherResidualGeometry) : ArithmeticFiniteness :=
  arithmeticFiniteness_of_drop_jets h (higherGeometry_iff_residual.mpr hg)

theorem atypicalLocus_of_jets_and_residual_geometry
    (h : CurveAndHigherJetTests) (hg : HigherResidualGeometry) : AtypicalLocusConjecture :=
  (arithmeticFiniteness_of_jets_and_residual_geometry h hg).atypicalLocus

theorem atypicalLocus_of_measurements_and_residual_geometry
    (h : CurveAndHigherScaledMeasurements) (hg : HigherResidualGeometry) : AtypicalLocusConjecture :=
  atypicalLocus_of_jets_and_residual_geometry h.jetTests hg

theorem atypicalLocus_of_sectors_and_residual_geometry
    (h : CurveAndHigherSectorMeasurements) (hg : HigherResidualGeometry) : AtypicalLocusConjecture :=
  atypicalLocus_of_jets_and_residual_geometry h.jetTests hg

end
end ZilberPink.Coordinates
