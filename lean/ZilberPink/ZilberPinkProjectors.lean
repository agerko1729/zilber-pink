import ZilberPink.GradingProjectorUniform
import ZilberPink.GradingProjectorRational
import ZilberPink.GradingLiePair
import ZilberPink.ZilberPinkPairs
import ZilberPink.SpinJetResidual

/-!
# Zilber–Pink and the uniform denominator estimate on one fiber at a time
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open GradingProjector

/-- For the variations tested, the required uniform estimate
permits an error in orbit dimension equal to the base dimension.
The estimate is unproved in general. -/
theorem analyticZilberPink_iff_projectors : AnalyticZilberPink ↔ Estimate :=
  analytic_iff_estimate

theorem genericAlgebraicZilberPink_iff_projectors :
    GenericAlgebraicZilberPink ↔ GenericPeriodModels ∧ Estimate := by
  rw [GenericAlgebraicZilberPink,←analyticZilberPink_iff_genericFactored,analyticZilberPink_iff_projectors]

theorem algebraicZilberPink_iff_projectors :
    AlgebraicZilberPink ↔ AlgebraicPeriodModels ∧ Estimate := by
  rw [algebraicZilberPink_iff_analytic,analyticZilberPink_iff_projectors]

theorem estimate_iff_matrices : Estimate ↔ GradingLie.MatrixTest :=
  analytic_iff_estimate.symm.trans GradingLie.analytic_iff_matrices

/-- An alternative on rational ambient opens, conditional on the
remaining integer tests in monodromy dimension six or at least eight.
Both uniform denominator bounds on the right are open. -/
theorem analyticZilberPink_iff_rationalProjectors
    (h : ScottMotion.RealSites.RemainingCertificates) {f : ℕ → ℕ} (hf : PointExcess.SmallOnRays f) :
    AnalyticZilberPink ↔ CMSweep.MovingComparison (GradingProjector.Arithmetic f) ∧
      CMSweep.MovingComparison (GradingProjector.Loss f) :=
  (ScottMotion.RealSites.analyticZilberPink_iff_rational_of_remainingCertificates h).trans (rational_iff hf)

end
end ZilberPink.Coordinates
