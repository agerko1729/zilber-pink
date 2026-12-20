import ZilberPink.PairProjectorRational
import ZilberPink.PermutedSpinCountable
import ZilberPink.GenericLevelImages

/-!
# Zilber–Pink and projectors on pairs of rationally irreducible factors
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

/-- A short list of rationally irreducible factors suffices. At each point
of excess it is enough to bound the denominator of a projector for some
pair from this list. The uniform bound is open in general. -/
theorem analyticZilberPink_iff_pairProjectors : AnalyticZilberPink ↔ PairProjector.ComplexEstimate :=
  PairProjector.analytic_iff_estimate

theorem genericAlgebraicZilberPink_iff_pairProjectors :
    GenericAlgebraicZilberPink ↔ GenericPeriodModels ∧ PairProjector.ComplexEstimate := by
  rw [GenericAlgebraicZilberPink,←analyticZilberPink_iff_genericFactored,analyticZilberPink_iff_pairProjectors]

theorem algebraicZilberPink_iff_pairProjectors :
    AlgebraicZilberPink ↔ AlgebraicPeriodModels ∧ PairProjector.ComplexEstimate := by
  rw [algebraicZilberPink_iff_analytic,analyticZilberPink_iff_pairProjectors]

/-- The arithmetic formulation tests both algebraic points and points with
excess in their smallest arithmetic envelopes. Ordinary conjugate traces
are a separate hypothesis, expressed here by the remaining integer tests. -/
theorem analyticZilberPink_iff_irreducibleEstimates (h : ScottMotion.RealSites.PoleData.ResidualCertificates) :
    AnalyticZilberPink ↔ PairProjector.ArithmeticEstimate ∧ PairProjector.EnvelopeEstimate :=
  (ScottMotion.RealSites.PoleData.analyticZilberPink_iff_rational_of_residualCertificates h).trans
    PairProjector.rational_iff_estimates
end
end ZilberPink.Coordinates
