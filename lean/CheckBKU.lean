import ZilberPink.BKUNonfilling
import ZilberPink.BKUMain
import ZilberPink.BKUAlgebraicCases
import ZilberPink.BKUPowerObstruction
import ZilberPink.GenericFiberApplications
import ZilberPink.OrbitComparisonHorizontal
import ZilberPink.Elliptic.Consequences

/-!
# The statement, the remaining hypothesis and proved cases

An axiom report is compatible with unproved mathematical hypotheses.
Read the types and the definitions below together. Audit.lean checks
the transitive axioms of the entire library.
-/

open ZilberPink ZilberPink.Coordinates

-- The general statement is a proposition. No unconditional proof is known here.
#print BKU.Conjecture
#print BKU.atypical
#print BKU.Dimensions
#print Variation.pathSpecial
#print maximalMembers

-- The quantitative estimate is equivalent to the conjecture and remains open.
#check BKU.conjecture_iff_projectors
#print axioms BKU.conjecture_iff_projectors
#print PairProjector.ComplexEstimate
#print IrreducibleFactors.Factor
#print PairProjector.Bound
#print PointExcess.drops
#print PairProjector.Witness
#print GradingProjector.Cert

-- The direct arithmetic route and a stronger premise that fails.
#check BKU.of_arithmetic
#check BKU.of_comparisons
#print RemainingRealizations
#print StablePowerFiniteness
#print ArithmeticPowerComparisons
#check not_arithmeticPowerComparisons
#print axioms not_arithmeticPowerComparisons

-- Descent is proved for full periods. The remaining two estimates are open.
#print Variation.ArithmeticSpecials
#check Variation.arithmetic_specials_of_filling
#print axioms Variation.arithmetic_specials_of_filling
#print WeightedVariation.FillingSource
#check WeightedVariation.FillingSource.powers
#print PairProjector.NonfillingBound
#check PairProjector.rational_iff_nonfilling
#check PairProjector.conjecture_iff_nonfilling_of_traces

-- The formulation involving algebraic period images has an extra requirement.
#check BKU.algebraic_iff
#print IntegralHodgeLocusConjecture
#print GenericPeriodModels

-- Unconditional cases. Read the rank and dimension restrictions in each type.
#check BKU.small_or_full
#print axioms BKU.small_or_full
#check BKU.rank_le_two
#check BKU.algebraic_empty

-- Finiteness can transfer at a single generic fiber. Horizontality is necessary.
#check WeightedVariation.plotMatch_iff_generic
#check WeightedVariation.OrbitMatch.finiteOptima
#check WeightedVariation.OrbitMatch.horizontal_domain

-- The elliptic theorem depends on the height of the input, through parameterCost.
#print Legendre.IsogenyHeight.FieldEstimate
#check Legendre.IsogenyHeight.fieldEstimate
#print axioms Legendre.IsogenyHeight.fieldEstimate
#check Legendre.IsogenyHeight.ellipticSum_comparison
#check Legendre.IsogenyHeight.ellipticSum_finite_of_patches_boundary
#check Legendre.IsogenyHeight.exists_matchIndex_three
