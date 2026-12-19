import ZilberPink.MeasuredBoundary
import ZilberPink.MeasuredSectorVolume
import ZilberPink.HorizontalJetConclusion

/-!
# Measurements on the powers of chosen arithmetic realizations

A polynomial bound on the band scale at one fixed
degree and order replaces the intrinsic height
estimate in the interior. The boundary still needs
an affine comparison and a generic volume bound.
-/

namespace ZilberPink.Coordinates.ModelObj

open Set

variable {B : ModelObj} {w : ℤ} {W : WeightedVariation B.M w}

def ScaledMeasurementPowers (B : ModelObj) {w : ℤ} (W : WeightedVariation B.M w) : Prop :=
  ∀ i : ℕ, let S := origin.power B i
    let V := (origin.joint B W i).V
    ∀ A, Chow.DefinedOverAlgebraics S.M.chow A →
      V.HasScaledMeasurements A ∧ (¬ IsCompact (S.M.value ⁻¹' A) → S.BandBoundaryComparison V A)

theorem ScaledMeasurementPowers.dropJetPowers (h : B.ScaledMeasurementPowers W) (hB : B.M.StableOverAlgebraics) :
    B.DropJetPowers W := by
  intro i S V A hA
  have hS := origin.power_stable B origin_stable hB i
  obtain ⟨hm,hb⟩ := h i A hA
  have ht : V.BandSamplesStayInside A := by
    by_cases hk : IsCompact (S.M.value ⁻¹' A)
    · exact V.bandSamplesStayInside_of_compact hS hk
    exact (hb hk).stayInside hS hA
  have hf := arithmetic_finite_of_band_tests hS hA (hm.bandInterior S.smooth hS) ht
  exact ⟨hm.dropJetPatches S.smooth hS,Variation.optimalHeightBound_of_finite hf,
    optimalBoundaryComparison_of_finite hf⟩

end ZilberPink.Coordinates.ModelObj

namespace ZilberPink.Coordinates

def CurveAndHigherScaledMeasurements : Prop :=
  ∀ (B : ModelObj) (r : ℕ) (V : Variation B.M r),
    (∀ z, Nonempty (FaithfulSpread B z)) →
    (sdim (whole B.X) = 1 ∧ V.data.p (whole B.X) = 1 ∨ 2 ≤ V.data.p (whole B.X)) →
    4 ≤ r → 2 ≤ V.data.a (whole B.X) → (∀ z, 4 ≤ V.monodromyDimension z) →
    ∃ R : V.MovingLoopRealization B.smooth, R.B.ScaledMeasurementPowers R.W

theorem CurveAndHigherScaledMeasurements.jetTests (h : CurveAndHigherScaledMeasurements) : CurveAndHigherJetTests := by
  intro B r V hB hd hv ha hm
  obtain ⟨R,hR⟩ := h B r V hB hd hv ha hm
  exact ⟨R,hR.dropJetPowers R.stable⟩

theorem atypicalLocus_of_scaled_measurements
    (hr : CurveAndHigherScaledMeasurements) (hg : HigherGeometryBeyondFiniteBoundary) : AtypicalLocusConjecture :=
  atypicalLocus_of_drop_jets hr.jetTests hg

end ZilberPink.Coordinates
