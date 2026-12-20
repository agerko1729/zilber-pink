import ZilberPink.GenericLevelImages
import ZilberPink.PairGainBound
import ZilberPink.IntegerCertificateFinite

/-!
# The two-fiber estimate and Zilber–Pink for pure integral variations
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open JointGrowth

/-- The analytic conjecture in coordinates is equivalent to a
two-fiber lower bound on every dense set of the specified systems.
The right-hand side has not been established in general. -/
theorem analyticZilberPink_iff_pairs :
    AnalyticZilberPink ↔ ComplexPairs (fun _ => 0) :=
  JointGrowth.analyticZilberPink_iff_pairs (PointExcess.smallOnRays_const 0)

/-- Restrict the algebraic period-image requirement to arithmetic
subgroups of the generic Mumford–Tate group. -/
theorem genericAlgebraicZilberPink_iff_pairs :
    GenericAlgebraicZilberPink ↔ GenericPeriodModels ∧ ComplexPairs (fun _ => 0) := by
  rw [GenericAlgebraicZilberPink,←analyticZilberPink_iff_genericFactored,analyticZilberPink_iff_pairs]

theorem algebraicZilberPink_iff_pairs :
    AlgebraicZilberPink ↔ AlgebraicPeriodModels ∧ ComplexPairs (fun _ => 0) := by
  rw [algebraicZilberPink_iff_analytic,analyticZilberPink_iff_pairs]

open Fuchsian.Infinitesimal.Equations.Filtered.IntegerCertificate

/-- Passing all eligible integer minor tests allows restriction of
the pair estimate to rational ambient opens. The closed input
inside such an open may still be complex. -/
theorem analyticZilberPink_iff_rationalPairs (h : GeneratorTest) :
    AnalyticZilberPink ↔ RationalPairs False (fun _ => 0) :=
  (TubeModel.analyticZilberPink_iff_rational_of_integral_traces (integral_iff_generators.mpr h)).trans
    (JointGrowth.rationalPointTest_iff_pairs (PointExcess.smallOnRays_const 0))
end
end ZilberPink.Coordinates
