import ZilberPink.AnalyticZilberPink
import ZilberPink.AtypicalLocusResidual
import ZilberPink.PeriodGeometry

/-!
# The arithmetic premises suffice without a finite-boundary assumption
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

theorem higherGeometryBeyondFiniteBoundary : HigherGeometryBeyondFiniteBoundary := by
  intro X _ _ n M hs r V _ _ _ _ _ z Γ hΓ hl _ _
  exact V.domainGeometry hs hΓ hl.domain

theorem noncompactGeometry : NoncompactGeometry :=
  noncompactGeometry_iff_higher.mpr (higherPeriodGeometry_iff_beyond_finite_boundary.mpr higherGeometryBeyondFiniteBoundary)

/-- Two remaining premises for one route to the general statement.
This uses comparisons for all stable weight-zero systems. -/
theorem analyticZilberPink_of_remaining (hr : RemainingRealizations) (hp : ArithmeticPowerComparisons) :
    AnalyticZilberPink := by
  rw [analyticZilberPink_iff_integral,integralZilberPink_iff_stalk,stalkZilberPink_iff,zilberPink_iff_atypicalLocus]
  exact atypicalLocus_of_remaining_inputs hr hp higherGeometryBeyondFiniteBoundary
end
end ZilberPink.Coordinates
