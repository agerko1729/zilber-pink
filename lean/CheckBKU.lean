import ZilberPink.BKUAlgebraicCases
import ZilberPink.BKURelativeModels
import ZilberPink.BKUFieldExceptions
import ZilberPink.BKUFieldOptimumFrozen
import ZilberPink.BKUFieldPositiveIndex
import ZilberPink.BKUFieldTraceMatch
import ZilberPink.BKUMembership
import ZilberPink.BKUSharp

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
