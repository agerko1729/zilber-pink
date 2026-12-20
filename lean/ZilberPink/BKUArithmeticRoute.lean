import ZilberPink.BKUDetectorPowers
import ZilberPink.BKUMain

/-!
# A route through ordinary traces, short tensors, interior jets and escaping samples
-/

namespace ZilberPink.Coordinates.BKU

open Function Set Filter
open scoped Topology
noncomputable section

open DomainQuotient

open AffinePrincipal

/-- The representatives are finite for each rational base and rank.
The three tests are on the base itself. No external power appears here. -/
def RationalComparisons : Prop :=
  ∀ (d : ℕ) (q : RationalPolynomial d) (hq : q ≠ 0),
    let B := obj (rationalMap d q) (rationalMap_ne hq)
    ∀ (r : ℕ) (V : Variation B.M r), V ∈ B.movingRepresentatives r →
      ∀ A, Chow.DefinedOverAlgebraics B.M.chow A →
        V.ShortPointBits (A ∩ {x | V.pointOrbitRank x + 2 ≤ V.data.a (whole B.X)}) ∧
          V.HasDropJetPatches A ∧ B.MotionEscapeTest V A

/-- Both inputs are open. The first gives passage to complex parameters.
The second gives the arithmetic height and two jet comparisons. -/
theorem of_rational_comparisons
    (traces : TubeModel.IntegralConjugateTraces) (estimates : RationalComparisons) : Conjecture :=
  conjecture_iff_analytic.mpr ((TubeModel.analyticZilberPink_iff_rational_of_integral_traces traces).mpr
    (rationalPointTest_of_short_detectors estimates))

end
end ZilberPink.Coordinates.BKU
