import ZilberPink.ArithmeticMatchBound

/-!
# Complex-base transfer via matches with point-dependent arithmetic targets
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

/-- Full target monodromy is required, but there is no compatibility
between choices of the auxiliary system at different points. -/
def VaryingArithmeticMatches : Prop :=
  ∀ (d : ℕ) (p : PrimeChart.Pol d) (hp : p ≠ 0),
    ¬ PrimeChart.ArithmeticProjection.Algebraic p →
    let A := AffinePrincipal.obj p hp
    ∀ (V : WeightedVariation A.M 0) (z : A.X), V.V.FullMonodromyLie A.smooth z →
      4 ≤ V.r → (∀ x, V.V.monodromyDimension x = V.r) →
      0 < d → V.V.data.p (whole A.X) = d → (d : ℤ) < V.V.data.a (whole A.X) →
      ¬ IsMeagre (A.M.value ⁻¹' V.arithmeticFullMatches)

theorem VaryingArithmeticMatches.fixed (h : VaryingArithmeticMatches) : ComplexAffineMatches := by
  intro d p hp hq A V z hf hr hm hd hi ha
  obtain ⟨B,W,_,hb,_,hn⟩ := V.nonmeagre_arithmeticFullMatches_iff.mp (h d p hp hq V z hf hr hm hd hi ha)
  exact ⟨B,W,hb,hn⟩

/-- Both the realization and the arithmetic estimate remain open. -/
theorem analyticZilberPink_iff_rationalPoints_of_varying (h : VaryingArithmeticMatches) :
    AnalyticZilberPink ↔ RationalPointTest :=
  analyticZilberPink_iff_rationalPoints_of_matches h.fixed
end
end ZilberPink.Coordinates
