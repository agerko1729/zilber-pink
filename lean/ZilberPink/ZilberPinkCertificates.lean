import ZilberPink.CoefficientMotionConclusion
import ZilberPink.RationalSweepWitness
import ZilberPink.AlgebraicZilberPink

/-!
# Zilber–Pink from one trace hypothesis and two bounds on Hodge tensors
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open Fuchsian.Infinitesimal.Equations.Filtered

/-- Conditional reduction for the universal analytic statement. All three
tests are open in the formalization. The trace hypothesis allows passage
to general complex bases. Neither point bound assumes that the constant
part of a variation is defined over the algebraic numbers. -/
theorem analyticZilberPink_iff_witnesses (h : CertificateTest) :
    AnalyticZilberPink ↔ RationalSweep.ArithmeticWitness ∧ CMSweep.MovingComparison PointWitness.LossDirections :=
  (analyticZilberPink_iff_rational_of_certificates h).trans RationalSweep.rationalPointTest_iff

theorem analyticZilberPink_of_certificates (h : CertificateTest) (ha : RationalSweep.ArithmeticWitness)
    (hc : CMSweep.MovingComparison PointWitness.LossDirections) : AnalyticZilberPink :=
  (analyticZilberPink_iff_witnesses h).mpr ⟨ha,hc⟩

/-- The version requiring the existence of reduced algebraic period images
also takes that existence statement as a hypothesis. -/
theorem algebraicZilberPink_of_certificates (hm : AlgebraicPeriodModels)
    (h : CertificateTest) (ha : RationalSweep.ArithmeticWitness)
    (hc : CMSweep.MovingComparison PointWitness.LossDirections) : AlgebraicZilberPink :=
  ⟨hm,(analyticZilberPink_of_certificates h ha hc).factored⟩
end
end ZilberPink.Coordinates
