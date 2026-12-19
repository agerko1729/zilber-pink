import ZilberPink.RationalPointReduction
import ZilberPink.PointRealizationLoop
import ZilberPink.MaximalPointZilberPink

/-!
# A single pointwise realization premise and two singleton criteria
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

/-- Conditional equivalence. The nonmeagre set of matches on each
remaining complex base and the rational singleton estimate are open. -/
theorem analyticZilberPink_iff_rationalPoints_of_matches (h : ComplexAffineMatches) :
    AnalyticZilberPink ↔ RationalPointTest :=
  (analyticZilberPink_iff_rational_of_matches h).trans rationalWholeTest_iff_points

theorem maximalPointTest_iff_rationalPoints_of_matches (h : ComplexAffineMatches) :
    MaximalPointTest ↔ RationalPointTest :=
  analyticZilberPink_iff_maximalPoints.symm.trans (analyticZilberPink_iff_rationalPoints_of_matches h)

theorem analyticZilberPink_of_rationalPointHeight (h : ComplexAffineMatches)
    (hb : ∀ E : EmbeddedSystem, E.RationalBase →
      ∃ H, ∀ x ∈ E.optimalPoints, E.V.intrinsicHeight (point x) ≤ H) :
    AnalyticZilberPink :=
  (analyticZilberPink_iff_rational_of_matches h).mpr (rationalWholeTest_iff_pointHeight.mpr hb)
end
end ZilberPink.Coordinates
