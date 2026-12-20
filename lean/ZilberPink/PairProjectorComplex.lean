import ZilberPink.IrredFactorsComplex
import ZilberPink.PairProjectorFinite

/-!
# The conjecture is equivalent to a pairwise projector estimate for short lists
-/

namespace ZilberPink.Coordinates.PairProjector

open Function Set Filter
open scoped Topology
noncomputable section

open WeightedVariation IrreducibleFactors
variable {B : ModelObj} {r : ℕ} {V : Variation B.M r} {z : B.X}

open AffinePrincipal PointExcess ModelObj

/-- The bound may depend on the system list and is required only if
the orbit rank loss of the whole list exceeds the dimension of the base. -/
def ComplexEstimate : Prop :=
  ∀ (d : ℕ) (p : PrimeChart.Pol d) (hp : p ≠ 0), let A := AffinePrincipal.obj p hp
    ∀ (z : A.X) (K : List (WeightedVariation A.M 0)), 0 < d → K.Nodup → K.length ≤ 2 * (d+1) →
      (∀ T ∈ K, Factor (B:=A) z T) → (d:ℤ) < (sum K).V.data.a (whole A.X) →
      Bound (B:=A) K (whole A.X) (PointExcess.drops False (sum K).V (whole A.X) 1)

theorem analytic_iff_estimate : AnalyticZilberPink ↔ ComplexEstimate := by
  constructor
  · intro h d p hp A z K _ _ _ _ _
    have hZ := zilberPink_iff_moving_generic_bound.mpr (analyticZilberPink_iff_moving.mp h)
    exact of_finite ((zilberPink_iff_numerical_nondensity.mp hZ).finiteOptima A (sum K).V) _
  intro h
  apply analytic_iff_complex.mpr
  intro d p hp A z K hd hK hn hf ha
  exact (h d p hp z K hd hK hn hf ha).nonDense (fun _ hx => hx.1)

end
end ZilberPink.Coordinates.PairProjector
