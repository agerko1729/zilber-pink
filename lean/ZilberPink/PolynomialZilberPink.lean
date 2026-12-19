import ZilberPink.AffinePointPolynomial

/-!
# A polynomial vanishing problem equivalent to Zilber–Pink in period coordinates
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

/-- No uniform degree or coefficient field is specified. The same
nonzero polynomial must work at every point of the given system. -/
def PointPolynomialTest : Prop :=
  ∀ (d : ℕ) (p : PrimeChart.Pol d) (hp : p ≠ 0),
    let B := AffinePrincipal.obj p hp
    ∀ (W : WeightedVariation B.M 0) (z : B.X), W.V.FullMonodromyLie B.smooth z →
      4 ≤ W.r → (∀ x, W.V.monodromyDimension x = W.r) →
      0 < d → W.V.data.p (whole B.X) = d → (d : ℤ) < W.V.data.a (whole B.X) →
      ∃ q : PrimeChart.Pol d, q ≠ 0 ∧ ∀ x : B.X, W.V.pointOrbitRank x + d < W.V.data.a (whole B.X) →
        MvPolynomial.eval (AffinePrincipal.back p x).val q = 0

/-- Neither side has an unconditional proof in this library. -/
theorem analyticZilberPink_iff_polynomial : AnalyticZilberPink ↔ PointPolynomialTest := by
  rw [analyticZilberPink_iff_points]
  constructor
  · intro h d p hp B W z hf hr hm hd he ha
    exact (AffinePrincipal.pointBound_iff_polynomial p hp W.V).mp (h d p hp W z hf hr hm hd he ha)
  intro h d p hp B W z hf hr hm hd he ha
  exact (AffinePrincipal.pointBound_iff_polynomial p hp W.V).mpr (h d p hp W z hf hr hm hd he ha)
end
end ZilberPink.Coordinates
