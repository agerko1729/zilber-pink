import ZilberPink.AffineRationalTest
import ZilberPink.AffineZilberPink
import ZilberPink.ABZMoving

/-!
# An equivalent rational-base test for the arithmetic part of the conjecture
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

theorem RationalWholeTest.finiteOptima (h : RationalWholeTest) (B : ModelObj)
    (hb : B.M.StableOverAlgebraics) {r : ℕ} (V : Variation B.M r) : V.FiniteOptima := by
  obtain ⟨S⟩ := V.exists_monodromySplit_smooth B.smooth (Classical.arbitrary B.X)
  exact S.finiteOptima_iff.mp ((affineWholeArithmetic_iff_rational.mpr h).weight_zero B hb S.joint)

theorem RationalWholeTest.joint (h : RationalWholeTest) (B : ModelObj) (hb : B.M.StableOverAlgebraics)
    (W : WeightedVariation B.M 0) : B.ArithmeticJointFinite W :=
  fun D hD i => h.arithmetic (D.power B i) (D.power_stable B hD hb i) (D.joint B W i)

/-- The forward direction includes arbitrary complex closed inputs and weights.
The converse only tests the whole complement of one rational equation. -/
theorem rationalWholeTest_iff_stable : RationalWholeTest ↔ ∀ B : ModelObj, B.M.StableOverAlgebraics →
    ∀ (r : ℕ) (V : Variation B.M r), V.FiniteOptima := by
  refine ⟨fun h B hb _ V => h.finiteOptima B hb V,fun h => ?_⟩
  apply affineWholeArithmetic_iff_rational.mp
  exact fun _ p hp ha W => h _ (AffinePrincipal.stable p ha hp) _ W.V _ isClosed_univ

theorem AnalyticZilberPink.rationalWholeTest (h : AnalyticZilberPink) : RationalWholeTest := by
  apply rationalWholeTest_iff_stable.mpr
  have hr := zilberPink_iff_moving_generic_bound.mpr (analyticZilberPink_iff_moving.mp h)
  exact fun B _ _ V => (zilberPink_iff_numerical_nondensity.mp hr).finiteOptima B V
end
end ZilberPink.Coordinates
