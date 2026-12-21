import ZilberPink.BKUAlgebraicCases
import ZilberPink.BKURelativeModels
import ZilberPink.BKUFieldExceptions
import ZilberPink.BKUFieldOptimumFrozen
import ZilberPink.BKUFieldPositiveIndex
import ZilberPink.BKUFieldTraceMatch
import ZilberPink.BKUMembership
import ZilberPink.BKUSharp
import ZilberPink.BKUAnchorEstimate
import ZilberPink.BKUAnchorFiberDimension
import ZilberPink.BKUAnchorFiberUniform
import ZilberPink.BKUAnchorOneArity
import ZilberPink.BKUAnchorOptimaTest
import ZilberPink.BKUAnchorPoint
import ZilberPink.BKUAnchorSimpleGroups
import ZilberPink.BKUAnchorStrata
import ZilberPink.BKUAnchorTupleOptimal
import ZilberPink.BKUAnchorCentralizer
import ZilberPink.BKUAnchorDefect
import ZilberPink.BKUBalanceOptimal
import ZilberPink.BKUBalancePeriod
import ZilberPink.BKUBalanceTernary
import ZilberPink.BKUBranchCriterion
import ZilberPink.BKUBranchProducts
import ZilberPink.BKUCrossDescent
import ZilberPink.BKUFiberBranchNecessary
import ZilberPink.BKUSupportRecenter

/-!
# Inspect the conjecture, the remaining premise and proved cases

The universal target is a proposition. The theorems below give
an equivalence and sufficient hypotheses. The project has no
unconditional proof of this proposition. See also Audit.lean.
-/

open ZilberPink ZilberPink.Coordinates

#print BKU.Conjecture
#print BKU.atypical
#print BKU.Dimensions
#print Variation.pathSpecial
#print maximalMembers

#check BKU.dimensions_iff
#check BKU.mem_atypical_iff
#print axioms BKU.mem_atypical_iff
#check BKU.closed_iff_maximal
#check BKU.conjecture_iff_projectors
#print axioms BKU.conjecture_iff_projectors
#print PairProjector.ComplexEstimate
#print PairProjector.Bound
#print PairProjector.Witness
#print GradingProjector.Cert

#check BKU.of_projectors
#print axioms BKU.of_projectors
#check Legendre.Reciprocal.threshold_sharp
#print axioms Legendre.Reciprocal.threshold_sharp

-- The blanket premise is false. Inspect the revised implication below.
#check not_arithmeticPowerComparisons
#print axioms not_arithmeticPowerComparisons
#check Legendre.Reciprocal.fixed_factor_obstruction
#print axioms Legendre.Reciprocal.fixed_factor_obstruction
#check Legendre.DisjointCusp.finite_curve_of_two_moving
#check Variation.ArithmeticPatch.rankJetTest_iff_defined_point
#check Variation.ArithmeticPatch.Representative.obstruction_of_optimal_point
#print axioms Variation.ArithmeticPatch.Representative.obstruction_of_optimal_point

#print StablePowerFiniteness
#check stablePowerFiniteness_iff_rational
#check BKU.selected_powers_iff
#check BKU.of_comparisons
#print axioms BKU.of_comparisons
#check BKU.of_arithmetic
#print axioms BKU.of_arithmetic

#print TubeModel.IntegralConjugateTraces
#print BKU.RationalComparisons
#check BKU.of_rational_comparisons
#print axioms BKU.of_rational_comparisons

#print BKU.RelativeComparisons
#print AffinePrincipal.OptimumTest
#check AffinePrincipal.ControlledPaths.optimumTest_iff
#check BKU.relativeComparisons_iff
#print axioms BKU.relativeComparisons_iff
#check AffinePrincipal.exists_controlledPaths
#print axioms AffinePrincipal.exists_controlledPaths

#print Fuchsian.Infinitesimal.TraceEvidence.GeometricTest
#check Fuchsian.Infinitesimal.TraceEvidence.integral_of_geometric
#check BKU.of_summands_and_bands
#print axioms BKU.of_summands_and_bands

#check Variation.ArithmeticPatch.short_projector_iff
#print axioms Variation.ArithmeticPatch.short_projector_iff
#check FieldProjector.minimum_short
#check Variation.ArithmeticPatch.leibnizLifts_iff_not_linearFailure
#check Variation.ArithmeticPatch.LinearFailure.frequently_separated
#check FieldProjector.allConjugatesMatch_iff
#check Fuchsian.ArithmeticConnection.max_iff_allConjugatesMatch
#check Legendre.Reciprocal.fixed_factor_projector_failure

#print FieldProjector.LiftLinear
#print BKU.ExceptionalDenominators
#check BKU.iff_arithmetic_exceptions
#print axioms BKU.iff_arithmetic_exceptions

#print Variation.envelopeGain
#check Variation.envelopeGain_minimum
#check Variation.envelope_contraction
#print axioms Variation.envelope_contraction
#check Variation.exists_defect_noncontraction
#check Variation.pathSpecial_defined_iff_algebraicPoint
#check Variation.arithmetic_optima_eq
#check Variation.optimum_all_projector_failure
#check Variation.envelopeGain_le_centralizer_increment
#print Variation.ProperNormalMonodromyIn
#check Variation.properNormalMonodromyIn_envelope
#check Variation.MonodromySplit.maximal_pathSpecial_defined_of_simple_rat
#check OwnEnvelope.power_eq
#check OwnEnvelope.optimum_defect_powerEnvelope
#check OwnEnvelope.uniform_conjugates_of_arithmetic_power
#print axioms OwnEnvelope.uniform_conjugates_of_arithmetic_power

#check RelativeExcess.minimum
#check RelativeExcess.optimal_tuple
#check RelativeExcess.exists_list
#print RelativeExcess.OneArity
#print RelativeExcess.RationalOneArity
#check RelativeExcess.finite_iff_oneArity
#check RelativeExcess.rational_iff_oneArity
#check BKU.iff_oneArity_of_traces
#print axioms BKU.iff_oneArity_of_traces

#print Variation.residualDrops
#print PairProjector.ResidualDropEstimate
#check IrreducibleFactors.estimate_iff_anchoredMaxima
#check PairProjector.rational_iff_residual_drops
#check BKU.iff_residual_drops_of_realizations
#print axioms BKU.iff_residual_drops_of_realizations

#check Variation.LocalHodgeRepresentation.gain_difference_le
#check PairProjector.residual_empty_ternary
#check PairProjector.bound_split_ternary_one
#check WeightedVariation.defined_of_images
#print axioms WeightedVariation.defined_of_images

#check ZilberPink.Fuchsian.Realization.le_one_of_supported_symmetry
#check ZilberPink.CurveMatch.exists_transfer_polynomial
#check Variation.coupled_finite
#check Variation.dual_finite
#check Variation.branch_curve_defect_iff
#print BKU.bothDominant
#check BKU.finite_bothDominant
#print axioms BKU.finite_bothDominant
#print Variation.FiniteSlices
#print BKU.outsideCurves
#check BKU.finite_curves_iff_factors
#check BKU.product_iff_points
#print axioms BKU.product_iff_points
#check LineProduct.doubleDrops_finite
#check BKU.mixed_product_divisors
#print axioms BKU.mixed_product_divisors

#print IntegralHodgeLocusConjecture
#print LocusAtLevel
#print GenericPeriodModels
#check BKU.algebraic_iff
#print axioms BKU.algebraic_iff

#check BKU.small_or_full
#print axioms BKU.small_or_full
#check BKU.split_ternary
#print axioms BKU.split_ternary

#check BKU.rank_le_two
#print axioms BKU.rank_le_two
#check BKU.algebraic_empty
#print axioms BKU.algebraic_empty
