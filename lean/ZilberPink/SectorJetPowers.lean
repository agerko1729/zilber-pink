import ZilberPink.SectorJetBoundary
import ZilberPink.HorizontalJetConclusion

/-!
# Measured jets in the interior and on escaping sequences

The boundary criterion allows varying horizontal
germs on arithmetic charts. This reduction retains
the sector, volume, and scale bounds.
-/

namespace ZilberPink.Coordinates.ModelObj

open Set

variable {B : ModelObj} {w : ℤ} {W : WeightedVariation B.M w}

def SectorMeasurementPowers (B : ModelObj) {w : ℤ} (W : WeightedVariation B.M w) : Prop :=
  ∀ i : ℕ, let S := origin.power B i
    let V := (origin.joint B W i).V
    ∀ A, Chow.DefinedOverAlgebraics S.M.chow A →
      V.HasScaledMeasurements A ∧ S.EscapeTest V A V.HasMeasuredSectorJets

theorem SectorMeasurementPowers.dropJetPowers (h : B.SectorMeasurementPowers W) (hB : B.M.StableOverAlgebraics) :
    B.DropJetPowers W := by
  intro i S V A hA
  have hS := origin.power_stable B origin_stable hB i
  obtain ⟨hm,hb⟩ := h i A hA
  have ht : V.BandSamplesStayInside A := hb.sectorJets.stayInside hS hA
  have hf := arithmetic_finite_of_band_tests hS hA (hm.bandInterior S.smooth hS) ht
  exact ⟨hm.dropJetPatches S.smooth hS,Variation.optimalHeightBound_of_finite hf,
    optimalBoundaryComparison_of_finite hf⟩

end ZilberPink.Coordinates.ModelObj

namespace ZilberPink.Coordinates

def CurveAndHigherSectorMeasurements : Prop :=
  ∀ (B : ModelObj) (r : ℕ) (V : Variation B.M r),
    (∀ z, Nonempty (FaithfulSpread B z)) →
    (sdim (whole B.X) = 1 ∧ V.data.p (whole B.X) = 1 ∨ 2 ≤ V.data.p (whole B.X)) →
    4 ≤ r → 2 ≤ V.data.a (whole B.X) → (∀ z, 4 ≤ V.monodromyDimension z) →
    ∃ R : V.MovingLoopRealization B.smooth, R.B.SectorMeasurementPowers R.W

theorem CurveAndHigherSectorMeasurements.jetTests (h : CurveAndHigherSectorMeasurements) : CurveAndHigherJetTests := by
  intro B r V hB hd hv ha hm
  obtain ⟨R,hR⟩ := h B r V hB hd hv ha hm
  exact ⟨R,hR.dropJetPowers R.stable⟩

theorem atypicalLocus_of_sector_measurements
    (hr : CurveAndHigherSectorMeasurements) (hg : HigherGeometryBeyondFiniteBoundary) : AtypicalLocusConjecture :=
  atypicalLocus_of_drop_jets hr.jetTests hg

end ZilberPink.Coordinates
