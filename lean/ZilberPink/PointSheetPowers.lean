import ZilberPink.PointSheetFiniteness
import ZilberPink.ZilberPinkReduction

/-!
# Arithmetic realization with height witnesses on ordinary powers

Polynomial bounds on the heights of arithmetic points
suffice for the witness requirement. The realizing
variation, interior jet tests, and tests on escaping
sequences remain hypotheses.
-/

namespace ZilberPink.Coordinates.ModelObj

open Set

variable {B : ModelObj} {w : ℤ} {W : WeightedVariation B.M w}

def PointWitnessJetPowers (B : ModelObj) {w : ℤ} (W : WeightedVariation B.M w) : Prop :=
  ∀ i : ℕ, let S := origin.power B i
    let V := (origin.joint B W i).V
    ∀ A, Chow.DefinedOverAlgebraics S.M.chow A →
      V.HasDropJetPatches A ∧ V.HasPointHeightWitnesses A ∧ S.EscapeTest V A V.HasSectorJets

theorem PointWitnessJetPowers.dropJetPowers (h : B.PointWitnessJetPowers W) (hB : B.M.StableOverAlgebraics) :
    B.DropJetPowers W := by
  intro i S V A hA
  obtain ⟨hj,hh,he⟩ := h i A hA
  have hS := origin.power_stable B origin_stable hB i
  have hf := arithmetic_finite_of_point_witnesses hS hA hj hh he
  exact ⟨hj,Variation.optimalHeightBound_of_finite hf,optimalBoundaryComparison_of_finite hf⟩

theorem pointWitnessJetPowers_of_heights (hB : B.M.StableOverAlgebraics)
    (h : ∀ i, let S := origin.power B i
      let V := (origin.joint B W i).V
      ∀ A, Chow.DefinedOverAlgebraics S.M.chow A →
        V.HasDropJetPatches A ∧ V.ArithmeticPointHeightBound A ∧ S.EscapeTest V A V.HasSectorJets) :
    B.PointWitnessJetPowers W := by
  intro i S V A hA
  obtain ⟨hj,hh,he⟩ := h i A hA
  exact ⟨hj,hh.pointHeightWitnesses (origin.power_stable B origin_stable hB i),he⟩

end ZilberPink.Coordinates.ModelObj

namespace ZilberPink.Coordinates

def CurveAndHigherPointWitnessJets : Prop :=
  ∀ (B : ModelObj) (r : ℕ) (V : Variation B.M r),
    (∀ z, Nonempty (FaithfulSpread B z)) →
    (sdim (whole B.X) = 1 ∧ V.data.p (whole B.X) = 1 ∨ 2 ≤ V.data.p (whole B.X)) →
    4 ≤ r → 2 ≤ V.data.a (whole B.X) → (∀ z, 4 ≤ V.monodromyDimension z) →
    ∃ R : V.MovingLoopRealization B.smooth, R.B.PointWitnessJetPowers R.W

theorem CurveAndHigherPointWitnessJets.jetTests (h : CurveAndHigherPointWitnessJets) : CurveAndHigherJetTests := by
  intro B r V hB hd hv ha hm
  obtain ⟨R,hR⟩ := h B r V hB hd hv ha hm
  exact ⟨R,hR.dropJetPowers R.stable⟩

theorem atypicalLocus_of_point_witness_jets (h : CurveAndHigherPointWitnessJets) : AtypicalLocusConjecture :=
  atypicalLocus_of_jets h.jetTests

end ZilberPink.Coordinates
