import ZilberPink.PointSectorEscape
import ZilberPink.PointSectorExceptional
import ZilberPink.PointSheetPowers

/-!
# Ordinary powers with exceptional point and sector tests

On each power one can bound the heights of arithmetic
points with orbit drops of at least two. More generally
the input can use the height witnesses. The escape test
admits either of the two scales.
-/

namespace ZilberPink.Coordinates.ModelObj

open Set

variable {B : ModelObj} {w : ℤ} {W : WeightedVariation B.M w}

def SheetJetPowers (B : ModelObj) {w : ℤ} (W : WeightedVariation B.M w) : Prop :=
  ∀ i : ℕ, let S := origin.power B i
    let V := (origin.joint B W i).V
    ∀ A, Chow.DefinedOverAlgebraics S.M.chow A →
      V.HasDropJetPatches A ∧ V.HasPointHeightWitnesses A ∧ S.SheetEscapeTest V A

theorem SheetJetPowers.pointWitnessJetPowers (h : B.SheetJetPowers W) (hB : B.M.StableOverAlgebraics) :
    B.PointWitnessJetPowers W := by
  intro i S V A hA
  obtain ⟨hj,hh,he⟩ := h i A hA
  exact ⟨hj,hh,he.escape (origin.power_stable B origin_stable hB i) hA hj hh⟩

theorem sheetJetPowers_of_exceptional (hB : B.M.StableOverAlgebraics)
    (h : ∀ i, let S := origin.power B i
      let V := (origin.joint B W i).V
      V.ArithmeticPointHeightBound {x | V.pointOrbitRank x + 2 ≤ V.data.a (whole S.X)} ∧
      ∀ A, Chow.DefinedOverAlgebraics S.M.chow A → V.HasDropJetPatches A ∧ S.SheetEscapeTest V A) :
    B.SheetJetPowers W := by
  intro i S V A hA
  obtain ⟨hh,he⟩ := h i
  obtain ⟨hj,he⟩ := he A hA
  exact ⟨hj,Variation.pointHeightWitnesses_of_exceptional (origin.power_stable B origin_stable hB i) hA hh,he⟩

end ZilberPink.Coordinates.ModelObj

namespace ZilberPink.Coordinates

def CurveAndHigherSheetJets : Prop :=
  ∀ (B : ModelObj) (r : ℕ) (V : Variation B.M r),
    (∀ z, Nonempty (FaithfulSpread B z)) →
    (sdim (whole B.X) = 1 ∧ V.data.p (whole B.X) = 1 ∨ 2 ≤ V.data.p (whole B.X)) →
    4 ≤ r → 2 ≤ V.data.a (whole B.X) → (∀ z, 4 ≤ V.monodromyDimension z) →
    ∃ R : V.MovingLoopRealization B.smooth, R.B.SheetJetPowers R.W

theorem CurveAndHigherSheetJets.jetTests (h : CurveAndHigherSheetJets) : CurveAndHigherJetTests := by
  intro B r V hB hd hv ha hm
  obtain ⟨R,hR⟩ := h B r V hB hd hv ha hm
  exact ⟨R,(hR.pointWitnessJetPowers R.stable).dropJetPowers R.stable⟩

theorem atypicalLocus_of_sheet_jets (h : CurveAndHigherSheetJets) : AtypicalLocusConjecture :=
  atypicalLocus_of_jets h.jetTests

end ZilberPink.Coordinates
