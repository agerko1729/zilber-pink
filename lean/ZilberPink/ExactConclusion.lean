import ZilberPink.ExactReduction
import ZilberPink.SectorJetPowers

/-!
# Finite atypical union conditional on arithmetic tests and period-image geometry
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

def HigherImageGeometry : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [IrreducibleSpace X] (n : ℕ)
    (M : ProjectiveModel X n) (hs : M.Smooth) (r : ℕ) (V : Variation M r),
    4 ≤ r → 2 ≤ V.data.p (whole X) → 2 ≤ V.data.a (whole X) →
      ¬ V.HasExtendingPullback → ¬ V.HasFiniteBoundaryPullback →
      ∀ (z : X) (Γ : Subgroup (RationalChange r)) (hΓ : V.monodromyGroup z ≤ Γ),
        V.ArithmeticLevel hs z Γ →
        (∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u) →
        (∀ e ∈ Γ, e.integral) → V.ResidualImageGeometry hΓ

theorem higherGeometry_iff_image :
    HigherPeriodGeometry ↔ HigherImageGeometry := by
  rw [higherPeriodGeometry_iff_beyond_finite_boundary]
  constructor
  · intro h X _ _ n M hs r V hr hp ha he hb z Γ hΓ hl hQ hi
    exact (V.domainGeometry_iff_residualImage hs hΓ hl.domain).mp
      (h X n M hs r V hr hp ha he hb z Γ hΓ hl hQ hi)
  intro h X _ _ n M hs r V hr hp ha he hb z Γ hΓ hl hQ hi
  exact (V.domainGeometry_iff_residualImage hs hΓ hl.domain).mpr
    (h X n M hs r V hr hp ha he hb z Γ hΓ hl hQ hi)

theorem arithmeticFiniteness_of_jets_and_image_geometry
    (h : CurveAndHigherJetTests) (hg : HigherImageGeometry) : ArithmeticFiniteness :=
  arithmeticFiniteness_of_drop_jets h (higherGeometry_iff_image.mpr hg)

theorem atypicalLocus_of_jets_and_image_geometry
    (h : CurveAndHigherJetTests) (hg : HigherImageGeometry) : AtypicalLocusConjecture :=
  (arithmeticFiniteness_of_jets_and_image_geometry h hg).atypicalLocus

theorem atypicalLocus_of_measurements_and_image_geometry
    (h : CurveAndHigherScaledMeasurements) (hg : HigherImageGeometry) : AtypicalLocusConjecture :=
  atypicalLocus_of_jets_and_image_geometry h.jetTests hg

theorem atypicalLocus_of_sectors_and_image_geometry
    (h : CurveAndHigherSectorMeasurements) (hg : HigherImageGeometry) : AtypicalLocusConjecture :=
  atypicalLocus_of_jets_and_image_geometry h.jetTests hg

end
end ZilberPink.Coordinates
