import ZilberPink.BKUDetectorPoints
import ZilberPink.ComparisonTraceRational
import ZilberPink.ABZMoving

/-!
# Detector estimates on exceptional points and on ordinary powers

A short invariant basis only supplies the height estimate.
Interior jet comparisons and the comparison at escaping samples
remain independent hypotheses.
-/

namespace ZilberPink.Coordinates

open Set AffinePrincipal
noncomputable section

namespace ModelObj

variable {B : ModelObj} {r : ℕ} {V : Variation B.M r} {A : Set B.X}

theorem finite_descent_of_short_detectors (hB : B.M.StableOverAlgebraics)
    (hA : Chow.DefinedOverAlgebraics B.M.chow A) (hw : V.weight = 0)
    (hh : V.ShortPointBits (A ∩ {x | V.pointOrbitRank x + 2 ≤ V.data.a (whole B.X)}))
    (hj : V.HasDropJetPatches A) (he : B.MotionEscapeTest V A) :
    (optima V.data.e (inside A)).Finite ∧
      ∀ Z ∈ optima V.data.e (inside A), Chow.DefinedOverAlgebraics B.M.chow (Z : Set B.X) := by
  have h := (hh.witnesses hw B.smooth).of_orbit_drop hB hA
  exact B.finite_descent_of_displaced_jets hB hA hj h he

/-- Bounds and tensor formats may depend on the power and the arithmetic input. -/
theorem arithmeticJointFinite_of_short_detectors (hB : B.M.StableOverAlgebraics)
    (W : WeightedVariation B.M 0)
    (h : ∀ i : ℕ, let S := origin.power B i
      let U := (origin.joint B W i).V
      ∀ A, Chow.DefinedOverAlgebraics S.M.chow A →
        U.ShortPointBits (A ∩ {x | U.pointOrbitRank x + 2 ≤ U.data.a (whole S.X)}) ∧
          U.HasDropJetPatches A ∧ S.MotionEscapeTest U A) :
    B.ArithmeticJointFinite W ∧ ∀ i, (origin.joint B W i).V.ArithmeticOptimaDescend := by
  have hs (i : ℕ) : (origin.joint B W i).V.ArithmeticOptimaDescend := by
    intro A hA
    obtain ⟨hh,hj,he⟩ := h i A hA
    exact finite_descent_of_short_detectors (origin.power_stable B origin_stable hB i)
      hA (origin.joint B W i).weight hh hj he
  exact ⟨(B.arithmeticJointFinite_iff_powers W hB).mpr (fun i A hA => (hs i A hA).1),hs⟩

end ModelObj

/-- The universal test only uses the finite list for each base and rank. -/
theorem rationalPointTest_of_short_detectors
    (h : ∀ (d : ℕ) (q : RationalPolynomial d) (hq : q ≠ 0),
      let B := obj (rationalMap d q) (rationalMap_ne hq)
      ∀ (r : ℕ) (V : Variation B.M r), V ∈ B.movingRepresentatives r →
      ∀ A, Chow.DefinedOverAlgebraics B.M.chow A →
        V.ShortPointBits (A ∩ {x | V.pointOrbitRank x + 2 ≤ V.data.a (whole B.X)}) ∧
          V.HasDropJetPatches A ∧ B.MotionEscapeTest V A) :
    RationalPointTest := by
  apply RationalWholeTest.pointTest
  apply rationalWholeTest_iff_representatives.mpr
  intro d q hq B r V hV
  have hB : B.M.StableOverAlgebraics := stable _ (rationalMap_algebraic q) _
  apply (V.arithmeticOptimaFinite_iff_drops hB).mp
  intro A hA
  obtain ⟨hh,hj,he⟩ := h d q hq r V hV A hA
  exact (ModelObj.finite_descent_of_short_detectors hB hA (B.movingRepresentatives_subset r hV).1 hh hj he).1

end
end ZilberPink.Coordinates
