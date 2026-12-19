import ZilberPink.PointRealizationPair
import ZilberPink.AffineArithmeticConclusion
import ZilberPink.AffineSingleReduction

/-!
# A pointwise realization test for the complex affine systems
-/

namespace ZilberPink.Coordinates

open Set
noncomputable section

/-- The target base and variation are fixed for each source
variation. No compatibility between the individual point
matches is required. Existence of such targets is open. -/
def ComplexAffineMatches : Prop :=
  ∀ (d : ℕ) (p : PrimeChart.Pol d) (hp : p ≠ 0),
    ¬ PrimeChart.ArithmeticProjection.Algebraic p →
    let A := AffinePrincipal.obj p hp
    ∀ (V : WeightedVariation A.M 0) (z : A.X), V.V.FullMonodromyLie A.smooth z →
      4 ≤ V.r → (∀ x, V.V.monodromyDimension x = V.r) →
      0 < d → V.V.data.p (whole A.X) = d → (d : ℤ) < V.V.data.a (whole A.X) →
      ∃ (B : ModelObj) (W : WeightedVariation B.M 0),
        B.M.StableOverAlgebraics ∧ ¬ IsMeagre (A.M.value ⁻¹' V.matchedPoints W)

theorem ComplexAffineMatches.single (h : ComplexAffineMatches) (ha : RationalWholeTest) :
    AffineSingleBound := by
  intro d p hp A V z hF hr hm hd he hu
  by_cases hb : PrimeChart.ArithmeticProjection.Algebraic p
  · exact Variation.openOrbitBound_of_numerical_nondense A.smooth
      (V.V.numerical_nondense_of_finiteOptima (ha.finiteOptima A (AffinePrincipal.stable p hb hp) V.V))
  obtain ⟨B,W,hB,hW⟩ := h d p hp hb V z hF hr hm hd he hu
  exact V.openOrbitBound_of_matches W (ha.finiteOptima B hB W.V) hW

theorem analyticZilberPink_iff_rational_of_matches (h : ComplexAffineMatches) :
    AnalyticZilberPink ↔ RationalWholeTest :=
  ⟨AnalyticZilberPink.rationalWholeTest,fun ha => analyticZilberPink_iff_single.mpr (h.single ha)⟩

end
end ZilberPink.Coordinates
