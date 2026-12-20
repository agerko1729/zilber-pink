import ZilberPink.BKUAnchorGrowth
import ZilberPink.BKURealizations

/-!
# Two routes from arithmetic projectors and joint excess to the conjecture
-/

namespace ZilberPink.Coordinates.BKU

open Function Set Filter
open scoped Topology
noncomputable section

open DomainQuotient

theorem iff_growth_of_traces (h : TubeModel.IntegralConjugateTraces) :
    Conjecture ↔ PairProjector.ArithmeticEstimate ∧ RelativeExcess.RationalGrowth :=
  (conjecture_iff_analytic.trans
    (TubeModel.analyticZilberPink_iff_rational_of_integral_traces h)).trans RelativeExcess.rational_iff_growth

theorem iff_growth_of_realizations (h : RemainingRealizations) :
    Conjecture ↔ PairProjector.ArithmeticEstimate ∧ RelativeExcess.RationalGrowth :=
  (iff_rational_of_realizations h).trans RelativeExcess.rational_iff_growth

end
end ZilberPink.Coordinates.BKU
