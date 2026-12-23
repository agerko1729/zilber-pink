import ZilberPink.BKUAnchorGrowth
import ZilberPink.BKURealizations
import ZilberPink.BKUAnchorSaturation

/-!
# The arithmetic estimate and one inequality on a power of each weight-one system
-/

/-!
## Two routes from arithmetic projectors and joint excess to the conjecture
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

/-! ## The test at one arity -/

namespace ZilberPink.Coordinates.RelativeExcess

open Function Set Filter
open scoped Topology
noncomputable section

open ProjectiveModel OwnEnvelope

/-- For each embedded system on a rational principal open, bound
joint own excess by strictly less than the arity on one nonempty
power. Only tuples of source-optimal singletons enter the estimate. -/
def RationalOneArity : Prop :=
  ∀ E : EmbeddedSystem, ∀ he : E.RationalBase, OneArity (B:=E.B) he.stable E.W

theorem rational_iff_oneArity : RationalPointTest ↔ PairProjector.ArithmeticEstimate ∧ RationalOneArity := by
  constructor
  · intro h
    have ha := (PairProjector.rational_iff_estimates.mp h).1
    exact ⟨ha,fun E he => (finite_iff_oneArity (B:=E.B) he.stable E.W
      (PairProjector.arithmetic_iff_estimate.mpr ha)).mp (h E he)⟩
  rintro ⟨ha,hg⟩ E he
  exact (finite_iff_oneArity (B:=E.B) he.stable E.W (PairProjector.arithmetic_iff_estimate.mpr ha)).mpr (hg E he)

end
end ZilberPink.Coordinates.RelativeExcess

namespace ZilberPink.Coordinates.BKU

theorem iff_oneArity_of_traces (h : TubeModel.IntegralConjugateTraces) :
    Conjecture ↔ PairProjector.ArithmeticEstimate ∧ RelativeExcess.RationalOneArity :=
  (conjecture_iff_analytic.trans
    (TubeModel.analyticZilberPink_iff_rational_of_integral_traces h)).trans RelativeExcess.rational_iff_oneArity

theorem iff_oneArity_of_realizations (h : RemainingRealizations) :
    Conjecture ↔ PairProjector.ArithmeticEstimate ∧ RelativeExcess.RationalOneArity :=
  (iff_rational_of_realizations h).trans RelativeExcess.rational_iff_oneArity

end ZilberPink.Coordinates.BKU
