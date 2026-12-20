import ZilberPink.BKUAlgebraicCases
import ZilberPink.BKUArithmeticRoute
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

#check BKU.of_comparisons
#print axioms BKU.of_comparisons
#check BKU.of_arithmetic
#print axioms BKU.of_arithmetic

#print TubeModel.IntegralConjugateTraces
#print BKU.RationalComparisons
#check BKU.of_rational_comparisons
#print axioms BKU.of_rational_comparisons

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
