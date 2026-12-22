import ZilberPink.PointBounds.Elliptic
import ZilberPink.BoundaryCount.Images
import ZilberPink.PointBounds.Comparison
import ZilberPink.PointBounds.Pairs
import ZilberPink.CommonPole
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

-- Polynomial modular invariants allow arbitrary constant coordinates.
#print ZilberPink.IncidenceCount.weightedCoordinates
#print ZilberPink.IncidenceCount.rationalDifferences
#check ZilberPink.Legendre.ModularValuation.ArithmeticSlices.proper
#check ZilberPink.Legendre.ModularValuation.ArithmeticSlices.projectors
#check ZilberPink.Coordinates.BKU.polynomial_modular
#print axioms ZilberPink.Coordinates.BKU.polynomial_modular
#check ZilberPink.Coordinates.PairProjector.polynomial_modular
#print axioms ZilberPink.Coordinates.PairProjector.polynomial_modular
#check ZilberPink.IncidenceCount.finite_loss_parameters
#check ZilberPink.Legendre.ModularValuation.FixedSlots.translated
#check ZilberPink.Legendre.ModularValuation.FixedSlots.two_moving
#print axioms ZilberPink.Legendre.ModularValuation.FixedSlots.two_moving
#check ZilberPink.Legendre.ModularValuation.FixedSlots.moving_iff
#check ZilberPink.Legendre.CM.Node.HeckeTarget.invariant_height_difference
#print axioms ZilberPink.Legendre.CM.Node.HeckeTarget.invariant_height_difference

-- The two estimates below are unconditional. Each finiteness statement
-- in arbitrary dimension fixes a denominator cutoff.
#print ZilberPink.Coordinates.RationalAdvance.ClearsAtMax
#check ZilberPink.Coordinates.RationalAdvance.lieDenominator_le_intrinsicHeight
#print axioms ZilberPink.Coordinates.RationalAdvance.lieDenominator_le_intrinsicHeight
#print ZilberPink.Coordinates.RationalAdvance.intrinsicExponent
#check ZilberPink.Coordinates.RationalAdvance.intrinsicHeight_le_lieDenominator
#print axioms ZilberPink.Coordinates.RationalAdvance.intrinsicHeight_le_lieDenominator
#check ZilberPink.Coordinates.RationalAdvance.finite_special_denominator
#check ZilberPink.Coordinates.RationalAdvance.finite_optima_denominator
#check ZilberPink.Coordinates.RationalAdvance.bounded_intrinsic_of_denominator

-- Global curve estimates. The first group has no level or properness premise.
#print ZilberPink.Coordinates.Variation.highOrbitLoss
#print ZilberPink.Coordinates.Variation.lossCost
#check ZilberPink.Coordinates.Variation.count_certificates
#print axioms ZilberPink.Coordinates.Variation.count_certificates
#check ZilberPink.Coordinates.Variation.count_loss
#check ZilberPink.Coordinates.Variation.count_intrinsic
#check ZilberPink.Coordinates.Variation.finite_curve_certificates
#check ZilberPink.ConjugateCount.finiteOptima_of_samples

-- Actual period images at a fixed level, including singularities.
#check ZilberPink.Coordinates.BKU.finite_exceptions_curve
#check ZilberPink.Coordinates.BKU.count_atypical_denominator
#print axioms ZilberPink.Coordinates.BKU.count_atypical_denominator
#check ZilberPink.Coordinates.BKU.count_atypical_intrinsic
#print axioms ZilberPink.Coordinates.BKU.count_atypical_intrinsic

-- The matching formulation is an open estimate.
#print ZilberPink.Coordinates.PairProjector.sizeTest
#print ZilberPink.Coordinates.PairProjector.matchingDrops
#print ZilberPink.Coordinates.PairProjector.MatchingEstimate
#check ZilberPink.Coordinates.PairProjector.conjecture_iff_matching
#print axioms ZilberPink.Coordinates.PairProjector.conjecture_iff_matching

-- The packet theorem requires many witnesses and imposes no Weil height bound.
#print ZilberPink.ConjugateCount.HeightAtMost
#check ZilberPink.ConjugateCount.finite_certificate_packets_global
#print axioms ZilberPink.ConjugateCount.finite_certificate_packets_global
#check ZilberPink.ConjugateCount.finite_elliptic_sum
#print axioms ZilberPink.ConjugateCount.finite_elliptic_sum
#check ZilberPink.ConjugateCount.moving_elliptic_iff_height
#print axioms ZilberPink.ConjugateCount.moving_elliptic_iff_height

#check ZilberPink.ConjugateCount.moving_elliptic_iff_polynomial_height

-- The height may grow polynomially with the degree of the projective point.
#print ZilberPink.ConjugateCount.projectiveDegree
#print ZilberPink.ConjugateCount.ProjectiveHeightAtMost
#check ZilberPink.ConjugateCount.finite_elliptic_polynomial_height
#print axioms ZilberPink.ConjugateCount.finite_elliptic_polynomial_height
#check ZilberPink.ConjugateCount.finite_represented_polynomial_height
