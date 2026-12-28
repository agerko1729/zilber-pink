import ZilberPink.ModularCusp.Example
import ZilberPink.BKUMain
import ZilberPink.SheafComparison.Base
import ZilberPink.SheafComparison.Locus
import ZilberPink.Geometric.Diagonal
import ZilberPink.Geometric.CentralizerGaps
import ZilberPink.Geometric.RelativeRank
import ZilberPink.GlobalCounts.ConjugateLines
import ZilberPink.Isolation.Residual
import ZilberPink.ModelConjugation.RetainedLoss
import ZilberPink.TernaryComparison.PointTests
import ZilberPink.TernaryComparison.Realization
import ZilberPink.TernaryComparison.UnipotentCovers
import ZilberPink.Monodromy.RankFour
import ZilberPink.AndreOort
import ZilberPink.BoundaryMatch.DoublePole

/-!
# Statement, open hypotheses and selected proved cases
The conjecture is open. An axiom report does not discharge the
hypotheses displayed below. Audit.lean checks the entire library.
-/

open ZilberPink ZilberPink.Coordinates

/-! ## Proper period maps -/

#print BKU.Conjecture
#print BKU.atypical
#print BKU.Dimensions
#print Variation.pathSpecial
#print maximalMembers
#check ModelObj.RegularIso.maximal_atypical_eq
#check StalkVariation.bku_of_iso
#print axioms StalkVariation.bku_of_iso

/-! ## Reduction to selected conjugates on moving bases -/

#print ArithmeticSamples.Moving
#print BKU.OnlyPointDrops
#print BKU.ShortOrbitEstimate
#print ModelConjugation.orbit
#print PointSeparator.ShortMember
#print PointSeparator.ShortLine
#check BKU.conjecture_iff_short_orbits
#print axioms BKU.conjecture_iff_short_orbits

/-! ## Reduction to estimates on isolated losses -/

#print PairProjector.ComplexEstimate
#check BKU.conjecture_iff_projectors
#print OrbitLoss.IsolatedFactorTest
#print OrbitLoss.IsolatedResidualEstimates
#print OrbitLoss.ResidualEstimates
#print OrbitLoss.residualPoints
#print OrbitLoss.needsGain
#print OrbitLoss.UnresolvedGain
#print OrbitLoss.UncoveredPairDegreeBound
#print OrbitLoss.UncoveredDenominators
#check OrbitLoss.conjecture_iff_residual_estimates
#print axioms OrbitLoss.conjecture_iff_residual_estimates

/-! ## Global counting with a cutoff -/

#print GradingProjector.Cert
#print GradingProjector.MemberBound
#print LinearDegree.shortNumerical
#check LinearDegree.degree_separation
#print LinearDegree.shortInSingular
#print LinearDegree.shortAtypical
#check LinearDegree.exists_shortAtypical
#check LinearDegree.degree_short_atypical
#print axioms LinearDegree.degree_short_atypical
#check PointSeparator.denominator_of_short_exact
#check ModelConjugation.finite_shortConjugates

/-! ## Unconditional geometric results and their limits -/

#check Variation.FiniteOptima.maximal_atypical
#check Variation.finiteOptima_iff_period_zero
#print Variation.commutingRank
#check Variation.finite_atypical_of_centralizer
#print axioms Variation.finite_atypical_of_centralizer
#check Variation.centralizer_limit
#check LinkCost.finite_end_restricted_numerical
#check Legendre.exists_numerical_diagonal
#check LinkCost.finite_end_curve_intersections
#print axioms LinkCost.finite_end_curve_intersections

/-! ## Rational three-dimensional ideals and selected finiteness cases -/

#print Variation.MonodromySplit.ClosedFiberRealization
#check Variation.MonodromySplit.closedFiber_of_ternary
#print axioms Variation.MonodromySplit.closedFiber_of_ternary
#print RankOneProducts.FrozenTernaryTest
#check BKU.ternaryConjecture_iff_frozenTernaryTest
#check BKU.ternary_meridian_powers
#check BKU.transvection_small
#print ZilberPink.Coordinates.NullPlane
#check Variation.finiteOptima_of_split_form
#check Variation.finiteOptima_split_four
#check Variation.monodromyDimension_of_invariant_line
#check Transvection.rational_complement
#check Variation.finiteOptima_reducible_four
#check BKU.rank_four_locus
#check BKU.split_four
#check Variation.finiteOptima_two_binary
#check Variation.finiteOptima_tensor_pair
#check ZilberPink.Legendre.tensor_pair_ranks
#print axioms ZilberPink.Coordinates.BKU.rank_four_locus
#print axioms ZilberPink.Legendre.tensor_pair_ranks
#check ZilberPink.Legendre.HeckeExcess.andre_oort
#check ZilberPink.Legendre.ModularValuation.finite_triple_of_two_poles_cm
#print axioms ZilberPink.Legendre.ModularValuation.finite_triple_of_two_poles_cm

-- Cusp criteria on irreducible complex modular curves.
#print ZilberPink.Legendre.ModularValuation.AsymptoticShifts
#print ZilberPink.Legendre.ModularValuation.JShiftPole
#print ZilberPink.Legendre.ModularValuation.JUnityPole
#check ZilberPink.Legendre.CM.TripleCusp.shiftBound
#print axioms ZilberPink.Legendre.CM.TripleCusp.shiftBound
#check ZilberPink.Legendre.ModularValuation.JShiftPole.full
#print axioms ZilberPink.Legendre.ModularValuation.JShiftPole.full
#check ZilberPink.Legendre.ModularValuation.JShiftPole.finite_drops
#print axioms ZilberPink.Legendre.ModularValuation.JShiftPole.finite_drops
#check ZilberPink.Legendre.ModularValuation.JShiftPole.proper
#print axioms ZilberPink.Legendre.ModularValuation.JShiftPole.proper
#check ZilberPink.Legendre.ModularValuation.JUnityPole.finite_classes
#print axioms ZilberPink.Legendre.ModularValuation.JUnityPole.finite_classes
#check ZilberPink.Legendre.ModularValuation.JUnityPole.proper
#print axioms ZilberPink.Legendre.ModularValuation.JUnityPole.proper
#check ZilberPink.Legendre.ModularValuation.CubicShifts.finite_parameters
#print axioms ZilberPink.Legendre.ModularValuation.CubicShifts.finite_parameters
#check ZilberPink.Legendre.ModularValuation.CubicShifts.exceptional_zero
#print axioms ZilberPink.Legendre.ModularValuation.CubicShifts.exceptional_zero
