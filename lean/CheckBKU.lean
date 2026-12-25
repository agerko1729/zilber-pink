import ZilberPink.Geometric.Positive
import ZilberPink.Geometric.Centralizer
import ZilberPink.Geometric.PeriodZero
import ZilberPink.CompactCounts.Meeting
import ZilberPink.GlobalCounts.Weights
import ZilberPink.GlobalCounts.Criterion
import ZilberPink.GlobalCounts.Modular
import ZilberPink.ModelConjugation.Criterion
import ZilberPink.ModelConjugation.Orbits
import ZilberPink.ModularIndices.Criterion
import ZilberPink.ModularIndices.Generic
import ZilberPink.ModularIndices.Powers
import ZilberPink.ModularOrbits
import ZilberPink.AndreOort
import ZilberPink.CompactCounts
import ZilberPink.PeriodBounds
import ZilberPink.HodgeHeight.Frozen
import ZilberPink.HodgeHeight.Descent
import ZilberPink.HodgeHeight.Volume
import ZilberPink.BoundaryMatch.Cubic
import ZilberPink.FilteredLie.Boundary
import ZilberPink.TernaryDescent.PeriodOne
import ZilberPink.TernaryDescent.Isotropic
import ZilberPink.Isolation.Projections
import ZilberPink.PlaneCurves.Products
import ZilberPink.Monodromy.Rigidity
import ZilberPink.Monodromy.Quadratic
import ZilberPink.BoundaryMatch.Example
import ZilberPink.BoundaryMatch.Centers
import ZilberPink.BoundaryMatch.Variations
import ZilberPink.Isolation.Theorem
import ZilberPink.TernaryHeight.MovingTwo
import ZilberPink.Isolation.Denominators
import ZilberPink.TernaryHeight.Curves
import ZilberPink.Slicing.Applications
import ZilberPink.FlagJets.Pointed
import ZilberPink.OrbitLoss.Curves
import ZilberPink.OrbitLoss.Surfaces
import ZilberPink.RationalCurves.Example
import ZilberPink.RationalCurves.Parameters
import ZilberPink.BoundaryCount.Images
import ZilberPink.PointBounds.Comparison
import ZilberPink.BKUNonfilling
import ZilberPink.BKUAlgebraicCases
import ZilberPink.OrbitComparisonHorizontal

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

-- The two universal level assertions are open. Their conjunction is exact.
#check BKU.conjecture_iff_levels
#print axioms BKU.conjecture_iff_levels
#print BKU.LowConjecture
#print OrbitLoss.LevelAtMost
#print BKU.HighAlgebraicity
#print OrbitLoss.properSpecial
#print OrbitLoss.MonodromyLevelAbove
#check OrbitLoss.monodromyLevelAbove_iff_simple

-- Smaller tests on moving factors, with two different thresholds.
#check OrbitLoss.conjecture_iff_estimate
#print OrbitLoss.SeparatedEstimate
#check OrbitLoss.conjecture_iff_nondensity
#print IrreducibleFactors.NeatFactor
#print OrbitLoss.Additive
#print OrbitLoss.HighCase
#print OrbitLoss.SameProfile
#print OrbitLoss.firstDrops
#print OrbitLoss.LowCase
#print PairProjector.minimalDrops

-- A source inequality alone need not imply period atypicality.
#check OrbitLoss.codimension_of_special
#check OrbitLoss.strict_of_level
#check OrbitLoss.ne_one_of_level
#check OrbitLoss.neat_special
#check OrbitLoss.finite_source_exceptions
#check OrbitLoss.closed_iff_maximal_surface
#check OrbitLoss.finite_atypical_iff_closed
#check BKU.neat_curve_iff_levels
#check OrbitLoss.count_strict
#check PairProjector.split_ternary_sublist
#check BKU.rank_two_sublist_surface

-- Counts of source divisors. The period-zero height estimate is open.
#print Slicing.lossTwo
#print Variation.FiniteOnLines
#print BKU.atypicalDivisors
#check Slicing.count_denominator
#print axioms Slicing.count_denominator
#check Slicing.count_intrinsic
#check Slicing.lossTwo_eq_divisors
#check BKU.count_divisor_denominator
#check BKU.count_divisor_intrinsic
#check Variation.FiniteOnLines.unirational_divisors
#check BKU.unirational_divisors
#check BKU.finite_positive_period_two
#check BKU.period_two_iff_height
#print axioms BKU.period_two_iff_height
#check Legendre.ModularDescent.rank_two_on_lines
#check Fuchsian.SpinSquare.Dimension.TernaryIdeals.on_lines
#check Fuchsian.SpinSquare.small_domains_on_lines

-- A curve can preserve the Hodge group and monodromy Lie algebra and still lose period dimension.
#print FlagJets.arc
#print FlagJets.exponent
#print FlagJets.Normalized
#check FlagJets.exists_curve
#print axioms FlagJets.exists_curve
#check FlagJets.uniform_arc
#print axioms FlagJets.uniform_arc
#check Variation.monodromy_eq_frozen_brackets
#check FlagJets.Determines.germ_iff
#check FlagJets.Determines.field_of_arc
#check FlagJets.taylor_of_rays
#check FlagJets.algebraic_ray_jets
#check FlagJets.algebraic_jets_of_rank_le_three
#print axioms FlagJets.algebraic_jets_of_rank_le_three
#check FlagJets.algebraic_jets_of_full
#print axioms FlagJets.algebraic_jets_of_full

-- Flag comparison, arithmetic frames and the projector on an envelope.
#check FlagJets.Recenter.move_of_arc
#check FlagJets.Recenter.comparesWith_iff_sample
#check FlagJets.Recenter.connection_of_comparison
#check FlagJets.Recenter.moving_arc_criterion
#print axioms FlagJets.Recenter.moving_arc_criterion
#check FlagJets.Recenter.exists_patch_sum
#check FlagJets.Recenter.returns_similarity
#check FlagJets.Recenter.regular_projector_sum
#check FlagJets.Recenter.regular_projector_of_invariant_ideals
#check FlagJets.Recenter.regular_projector_adjoint
#check FlagJets.Recenter.NearNormalizing.algebraic_projector
#print axioms FlagJets.Recenter.regular_projector_adjoint
#check FlagJets.Recenter.LegendreSquare.generic_rank
#check FlagJets.Recenter.LegendreSquare.diagonal_rank
#check FlagJets.Recenter.LegendreSquare.exists_diagonal
#check FlagJets.Recenter.LegendreSquare.regular_projector

-- Projector denominators for split ternary systems
#check ZilberPink.Coordinates.TernaryHeight.legendre_correspondence
#check ZilberPink.Coordinates.TernaryHeight.split_denominator
#check ZilberPink.Coordinates.TernaryHeight.split_height_powers
#check ZilberPink.Coordinates.TernaryHeight.moving_split_height_powers
#check ZilberPink.Coordinates.TernaryHeight.full_split_height_powers
#check ZilberPink.Coordinates.TernaryHeight.moving_denominator
#check ZilberPink.Coordinates.TernaryHeight.finite_projective_of_ternary
#check ZilberPink.Coordinates.TernaryHeight.finite_scalar_of_ternary

-- Reciprocal projections of complex modular curves
#check ZilberPink.Legendre.CM.Node.HeckeTarget.reciprocal_poly_height
#check ZilberPink.Legendre.CM.Node.HeckeTarget.quartic_ordinary_match
#check ZilberPink.Legendre.ModularValuation.reciprocal_triple
#check ZilberPink.Legendre.ModularValuation.quartic_triple
#check ZilberPink.Legendre.ModularValuation.reciprocal_pairs
#check ZilberPink.Legendre.ModularValuation.reciprocal_optima
#check ZilberPink.Legendre.ModularValuation.quartic_example
#print axioms ZilberPink.Coordinates.TernaryHeight.moving_split_height_powers
#print axioms ZilberPink.Legendre.ModularValuation.quartic_example

-- Equivalent estimates at isolated points and finite sections of a fixed VHS
#check ZilberPink.Coordinates.OrbitLoss.conjecture_iff_isolated_estimate
#check ZilberPink.Coordinates.OrbitLoss.conjecture_iff_isolated_finiteness
#check ZilberPink.Coordinates.OrbitLoss.conjecture_iff_isolated_nondensity
#check ZilberPink.Coordinates.OrbitLoss.isolated_low_count
#check ZilberPink.Coordinates.OrbitLoss.pair_or_individual
#check ZilberPink.Coordinates.BKU.high_iff_maximal_points
#check ZilberPink.Coordinates.RankSections.sections_exist
#check ZilberPink.Coordinates.RankSections.Sections.closed_iff
#check ZilberPink.Coordinates.RankSections.Sections.finite_optima
#check ZilberPink.Coordinates.RankSections.bku_sections
#check ZilberPink.Coordinates.RankSections.AtypicalSections.finite_positive
#check ZilberPink.Coordinates.MovingTwo.elliptic
#check ZilberPink.Coordinates.BKU.ternary_moving_two
#check ZilberPink.Coordinates.TernaryHeight.generic_split_height_powers
#check ZilberPink.Coordinates.TernaryHeight.generic_split_correspondence
#check ZilberPink.Coordinates.TernaryHeight.generic_correspondence
#check ZilberPink.Coordinates.TernaryHeight.split_power_specials
#check ZilberPink.Coordinates.TernaryHeight.full_split_power_envelope_bound
#check ZilberPink.Coordinates.TernaryHeight.moving_list_power_specials
#check ZilberPink.Coordinates.PairProjector.bound_iff_arithmetic_witnesses
#check ZilberPink.Coordinates.PairProjector.split_polynomial_witness
#check ZilberPink.Fuchsian.SpinSquare.Dimension.small_domains
#print axioms ZilberPink.Coordinates.OrbitLoss.conjecture_iff_isolated_estimate
#print axioms ZilberPink.Coordinates.RankSections.bku_sections
#print axioms ZilberPink.Coordinates.BKU.ternary_moving_two
#print axioms ZilberPink.Coordinates.TernaryHeight.full_split_power_envelope_bound
#check ZilberPink.Coordinates.RankSections.AtypicalSections.finite_iff_height
#check ZilberPink.Coordinates.RankSections.bound_iff_marked
#check ZilberPink.Coordinates.RankSections.Sections.closed_iff_bound
#check ZilberPink.Coordinates.RankSections.Sections.bound_excessive
#print axioms ZilberPink.Coordinates.RankSections.Sections.closed_iff_bound

-- One boundary point for modular triples and the disjoint-pair test
#print ZilberPink.Legendre.CM.Disk.LimitPair
#print ZilberPink.Legendre.CM.Ordinary.incompatible
#print ZilberPink.Legendre.ModularValuation.BoundaryPoint
#check ZilberPink.Legendre.ModularValuation.BoundaryPoint.finite_triple
#check ZilberPink.Legendre.ModularValuation.PairBoundary.finite
#check ZilberPink.Legendre.ModularValuation.finite_curve_of_criteria
#check ZilberPink.Legendre.CM.PoleLimits.exists_isolated_pole
#check ZilberPink.Legendre.ModularValuation.endpoint_example
#check ZilberPink.Legendre.CM.Ordinary.independent_centers
#print ZilberPink.Legendre.ModularValuation.CurveTests
#check ZilberPink.Legendre.ModularValuation.select_dimension_le_period
#check ZilberPink.Legendre.ModularValuation.bku_of_curve_tests
#check ZilberPink.Legendre.ModularValuation.CurveTests.with_fixed
#check ZilberPink.Legendre.ModularValuation.CurveTests.bku
#print axioms ZilberPink.Legendre.ModularValuation.CurveTests.bku

-- Hodge indices bound the Jordan blocks of peripheral monodromy.
#check Width.noRun_longest
#check Variation.holomorphicDisk_unipotent_gaps
#print axioms Variation.holomorphicDisk_unipotent_gaps
#check Variation.meridian_unipotent_runs
#check GroupRigidity.moving_cusp_bound
#check GroupRigidity.rigidity_of_two_indices

-- Small monodromy from three quadratic returns, including infinity.
#print Variation.ScalarExceptThree
#check Variation.monodromyDimension_of_quadratic_meridians
#check Variation.quadratic_meridians_of_gaps
#check Variation.quadratic_meridians_proper_bku
#check Variation.quadratic_meridians_neat
#check Variation.quadratic_meridians_not_proper
#print axioms Variation.quadratic_meridians_not_proper
#check Variation.quadratic_meridians_pullback_fixed
#print axioms Variation.quadratic_meridians_pullback_fixed

-- Local analytic covers with arithmetic changes of filtered Lie frame.
#check FlagJets.Recenter.moving_comparison_iff_patch
#print FlagJets.Recenter.ArithmeticLieAtlas
#check FlagJets.Recenter.moving_comparison_iff_atlas
#check FlagJets.Recenter.moving_atlas_iff_sample
#check FlagJets.Recenter.moving_atlas_of_small_ideals
#print axioms FlagJets.Recenter.moving_atlas_of_small_ideals
#print axioms FlagJets.Recenter.moving_comparison_iff_patch
#check FlagJets.Recenter.moving_atlas_of_arc
#check FlagJets.Recenter.moving_atlas_of_meridians

-- Projecting a maximal orbit drop and bounding the period-zero locus.
#check Variation.LocalHodgeRepresentation.maximal_projection
#check OrbitLoss.isolated_projection
#print OrbitLoss.ProfileBound
#check OrbitLoss.ProfileBound.finite_flat_two
#print axioms OrbitLoss.ProfileBound.finite_flat_two

-- Integral polynomial products bound the heights of matched pairs.
#check IncidenceCount.Plane.BalancedProduct.matched
#print axioms IncidenceCount.Plane.BalancedProduct.matched

-- Global coordinate gluing for the moving adjoint. The general trace test stays open.
#print Descent.ZariskiPresentation
#check Descent.zariski_iff_patch
#check Descent.zariski_iff_arc
#check Descent.zariski_arc_traces
#check Descent.zariski_of_small_ideals
#print axioms Descent.zariski_of_small_ideals
#print axioms Descent.zariski_arc_traces
#check Descent.ZariskiPresentation.curvature_eq_zero
#check Descent.ZariskiPresentation.transport_cocycle
#check Descent.ZariskiPresentation.transport_intertwines
#check Descent.ZariskiPresentation.transport_matches
#print axioms Descent.ZariskiPresentation.transport_matches
#check Descent.ZariskiPresentation.exists_field
#check Descent.ZariskiPresentation.exists_field_base
#check Descent.ZariskiPresentation.transport_jets
#check Descent.ternary_sum
#check Descent.zariski_of_rank_two_sum
#check Descent.exists_six_dimensional_presentation
#print axioms Descent.zariski_of_rank_two_sum

-- Regularity on all meromorphic arcs is an actual consequence of visible descent.
#print Fuchsian.LogFrameAt
#check Descent.ZariskiPresentation.log_boundary
#print axioms Descent.ZariskiPresentation.log_boundary
#check Fuchsian.Saturation.perturbation
#check Descent.ZariskiPresentation.regular_logGauge
#check GradingProjector.carried_rational_iff
#check GradingProjector.certified_conjugate
#check Variation.special_defined_iff_rank_test
#print Descent.ZariskiPresentation.RationalAtDrops
#check Descent.ZariskiPresentation.special_defined
#check Descent.ZariskiPresentation.optimum_defined
#print Variation.RationalLossWitnesses
#check Descent.ZariskiPresentation.witnesses
#check Variation.RationalLossWitnesses.finiteOptima_iff
#check BKU.curve_of_rational_comparison
#print axioms BKU.curve_of_rational_comparison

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

-- At one match, height and least determinant are bounded in terms of degree.
#print IncidenceCount.ComplexRatio
#print IncidenceCount.ComplexRatio.separate
#print IncidenceCount.ComplexRatio.pair
#print IncidenceCount.relatedJ
#print Legendre.CM.Correspondence
#check IncidenceCount.ComplexRatio.first_height
#print axioms IncidenceCount.ComplexRatio.first_height
#check IncidenceCount.ComplexRatio.polynomial_level
#check IncidenceCount.ComplexRatio.finite_degree

section
open Legendre.ModularValuation
#print RationalImage.TwoConditions
#print RationalImage.TwoMatches
#check RationalImage.finite_two_conditions
#print axioms RationalImage.finite_two_conditions
#check RationalImage.rational_curve
#check RationalImage.rational_system
#check RationalImage.rational_projectors
#check RationalImage.rational_proper
#print axioms RationalImage.rational_proper

-- Neither residual finiteness test is proved here.
#print HigherProjection
#print HigherTriples
#print HigherPairs
#check curveFiniteness_iff_nonrational
#print axioms curveFiniteness_iff_nonrational
end

-- No height, motion or algebraicity assumption on the punctured line.
#print Variation.IsElliptic
#check Legendre.ModularDescent.elliptic_line
#check Legendre.ModularDescent.line_projectors
#check BKU.elliptic_line
#print axioms BKU.elliptic_line
#check BKU.finite_elliptic_line_exceptions
#print axioms BKU.finite_elliptic_line_exceptions

-- Period dimension can be smaller than the dimension of the base.
#check Variation.exists_period_line
#check Variation.finite_of_period_lines
#check Legendre.ModularDescent.elliptic_unirational
#check Legendre.ModularDescent.rank_two_line
#check Legendre.ModularDescent.rank_two_line_projectors
#check Legendre.ModularDescent.represented_line_projectors
#check BKU.rank_two_period_curve
#print axioms BKU.rank_two_period_curve

-- Actual integral variations with rational three-dimensional moving ideals.
#print Variation.UnipotentGenerators
#print Fuchsian.SpinSquare.Dimension.TernaryIdeals
#check Fuchsian.SpinSquare.Dimension.TernaryIdeals.split_with_fixed
#print NeatLevel
#check AffineLine.unipotentGenerators_of_neat
#check BKU.neat_ternary_ideals
#print axioms BKU.neat_ternary_ideals
#check BKU.unipotent_ternary_ideals
#print axioms BKU.unipotent_ternary_ideals
#check BKU.ternary_period_curve
#print axioms BKU.ternary_period_curve

-- The orbit bound is on monodromy of each moving summand. There is
-- no lattice rank bound and no rationality test on individual ideals.
#print Variation.monodromyOrbitRank
#check Variation.MonodromySplit.rank_three_of_monodromy_one
#check BKU.small_domains_line
#print axioms BKU.small_domains_line
#check BKU.small_domains_period_curve
#print axioms BKU.small_domains_period_curve

-- At the levels of the conjecture, the unresolved losses on a
-- punctured line have witnesses on one, two or three selected systems.
#check BKU.maximal_iff_finiteOptima_curve
#print IrreducibleFactors.SimpleMoving
#print PairProjector.large
#print PairProjector.shortLoss
#check PairProjector.line_iff_short
#check BKU.neat_line_iff_short
#print axioms BKU.neat_line_iff_short

-- A weight-zero case of ComplexEstimate in dimension one.
#print Fuchsian.SpinSquare.SplitTernary
#check Fuchsian.SpinSquare.charts_of_split_lattice
#check Fuchsian.SpinSquare.split_lattice_of_unipotents
#check Fuchsian.SpinSquare.split_ternary_line
#check PairProjector.split_ternary_principal
#print axioms PairProjector.split_ternary_principal
#check PairProjector.neat_ternary_principal
#print axioms PairProjector.neat_ternary_principal
#check PairProjector.unipotent_ternary_principal
#print axioms PairProjector.unipotent_ternary_principal

-- An eligible four-factor list realizes the perfect matching.
#check Fuchsian.SpinSquare.elliptic_split
#check PairProjector.realize_split_factors
#check PairProjector.exists_split_matching
#print axioms PairProjector.exists_split_matching

#check Schneider.ExpPeriod.algebraic_discriminant_bound
#check Schneider.Tate.finite_discriminant_bound
#check Legendre.CM.singular_height_subpower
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
#check ZilberPink.ConjugateCount.finite_elliptic_polynomial_height_complex
#print axioms ZilberPink.ConjugateCount.finite_elliptic_polynomial_height_complex

-- Exact transport for the moving adjoint. Neither monodromy nor the
-- field comparison is required to preserve the individual ideals.
#print ZilberPink.Fuchsian.SpinSquare.Dimension.TernaryIdeals
#print ZilberPink.Coordinates.Descent.ZariskiPresentation.RationalTransport
#check ZilberPink.Coordinates.Descent.zariski_rational_of_ternary
#check ZilberPink.Coordinates.Descent.ternary_of_small_factors
#check ZilberPink.Coordinates.Descent.ZariskiPresentation.RationalTransport.equalities
#check ZilberPink.Coordinates.Descent.ZariskiPresentation.RationalTransport.number_field
#check ZilberPink.Coordinates.Descent.legendre_rational_transport_at_loss
#print axioms ZilberPink.Coordinates.Descent.zariski_rational_of_ternary

-- How many conjugates are needed in the counting argument?
#print ZilberPink.Coordinates.Variation.favorableTuples
#check ZilberPink.Coordinates.Variation.finite_favorable_orbits
#check ZilberPink.Coordinates.Descent.ternary_curve_criterion
#print axioms ZilberPink.Coordinates.Descent.ternary_curve_criterion

-- The period rank comparison holds without rational transport.
-- The numerical test also needs rational transport. It omits the
-- singularity branch of the conjecture.
#check ZilberPink.Coordinates.Descent.ZariskiPresentation.period_action
#check ZilberPink.Coordinates.Descent.RationalJetComparisons.numerical_action
#check ZilberPink.Coordinates.Descent.RationalJetComparisons.optima_action
#check ZilberPink.Coordinates.Descent.ZariskiPresentation.RationalTransport.complex_optima
#check ZilberPink.Coordinates.Descent.RationalJetComparisons.complex_inputs

-- Complex inputs can require a field of positive transcendence degree.
#print ZilberPink.ConjugateCount.relativeDegree
#print ZilberPink.Coordinates.Variation.smallConjugates
#check ZilberPink.Coordinates.Variation.finite_relative_orbits
#check ZilberPink.Coordinates.Variation.LossConjugates.finiteOptima_iff_relative

-- The absolute algebraicity theorem on an arithmetic curve uses
-- full generic orbit dimension from monodromy.
#print ZilberPink.Coordinates.Variation.OrbitFromMonodromy
#check ZilberPink.Coordinates.Variation.ternary_curve_reduction
#check ZilberPink.Coordinates.Variation.algebraicPoint_of_ternary_drop
#check ZilberPink.Coordinates.Variation.ternary_criterion_on_curve
#print axioms ZilberPink.Coordinates.Descent.ZariskiPresentation.RationalTransport.complex_optima
#print axioms ZilberPink.Coordinates.Variation.algebraicPoint_of_ternary_drop

-- On a complex principal open, finitely many parameters suffice.
-- They need not be algebraic. A choice of comparison can depend
-- on both the point and the field automorphism.
#print ZilberPink.Coordinates.Descent.RationalJetComparisons
#check ZilberPink.Coordinates.Descent.finite_parameters_jets
#check ZilberPink.Coordinates.Descent.ternary_jet_comparisons
#check ZilberPink.Coordinates.Descent.RationalJetComparisons.equalities
#check ZilberPink.Coordinates.Descent.RationalJetComparisons.complex_optima
#print axioms ZilberPink.Coordinates.Descent.ternary_jet_comparisons

-- Arbitrary fixed parts on complex curves. The line tests can
-- overestimate the original losses. The cost bound remains open.
#check ZilberPink.Coordinates.Variation.complex_curve_reduction
#check ZilberPink.Coordinates.Descent.frozen_criterion
#check ZilberPink.Coordinates.Variation.ternary_curve_field
#check ZilberPink.Coordinates.Variation.complex_ternary_criterion
#check ZilberPink.Coordinates.BKU.finiteOptima_iff_atypical_curve
#print axioms ZilberPink.Coordinates.Variation.ternary_curve_field
#print axioms ZilberPink.Coordinates.Variation.complex_ternary_criterion
#check ZilberPink.Legendre.Reciprocal.exists_ternary_nonalgebraic_loss

-- Arbitrary same-weight systems on two smooth complex curves.
#check ZilberPink.Coordinates.Variation.coupledCurves_finite
#check ZilberPink.Coordinates.BKU.dominatingBoth_finite
#print axioms ZilberPink.Coordinates.BKU.dominatingBoth_finite

-- Fields of definition. The common parameters may be transcendental.
#print ZilberPink.Coordinates.SpinProduct.HasTernaryIdeals
#print ZilberPink.Coordinates.Variation.CommonField
#check ZilberPink.Coordinates.ModelObj.CountableConjugates.equations
#check ZilberPink.Coordinates.SpinProduct.HasTernaryIdeals.common_field
#check ZilberPink.Coordinates.Variation.CommonField.optima
#check ZilberPink.Coordinates.SpinProduct.HasTernaryIdeals.arithmetic
#check ZilberPink.Coordinates.SpinProduct.HasTernaryIdeals.power_arithmetic
#print axioms ZilberPink.Coordinates.SpinProduct.HasTernaryIdeals.common_field

-- On a higher-dimensional base the theorem counts subvarieties.
#check ZilberPink.Coordinates.Variation.SquareSites.uniform_frozen
#check ZilberPink.Coordinates.Variation.MonodromySplit.special_descent_zero
#check ZilberPink.Coordinates.BKU.finite_ternary_transcendental
#check ZilberPink.Coordinates.BKU.finite_nonarithmetic_period_one
#print axioms ZilberPink.Coordinates.BKU.finite_nonarithmetic_period_one

-- Conditional reductions. The bounds remain open.
#print ZilberPink.Coordinates.BKU.TernaryConjecture
#print ZilberPink.Coordinates.Variation.IsolatedFieldBound
#check ZilberPink.Coordinates.BKU.ternaryConjecture_iff_field_bound
#print ZilberPink.Coordinates.RankOneProducts.FrozenTernaryAt
#print ZilberPink.Coordinates.RankOneProducts.TernaryProperAt
#print ZilberPink.Coordinates.RankOneProducts.StableTernaryProper
#check ZilberPink.Coordinates.RankOneProducts.frozenTernaryTest_iff_proper
#print ZilberPink.Coordinates.SpinProduct.ThreePointBound
#check ZilberPink.Coordinates.SpinProduct.threePointBound_iff_period_one
#print axioms ZilberPink.Coordinates.SpinProduct.threePointBound_iff_period_one
#check ZilberPink.Coordinates.SpinProduct.threePointBound_iff_proper
#print axioms ZilberPink.Coordinates.SpinProduct.threePointBound_iff_proper

-- On the thrice-punctured sphere the estimate holds when the
-- ternary ideals are loop-invariant and rationally isotropic.
#check ZilberPink.Coordinates.SquaredLine.monodromy
#check ZilberPink.Fuchsian.SpinSquare.split_lattice_of_squares
#check ZilberPink.Fuchsian.SpinSquare.Dimension.thrice_isotropic_list
#check ZilberPink.Coordinates.SpinProduct.threePointBound_isotropic
#check ZilberPink.Coordinates.BKU.thrice_isotropic
#print axioms ZilberPink.Coordinates.SpinProduct.threePointBound_isotropic
#print axioms ZilberPink.Coordinates.BKU.thrice_isotropic

-- The integral order on End(V) and the remaining uniform bound.
#print HodgeCommutant.integralCommutant
#print HodgeCommutant.discriminant
#print Variation.endDiscriminant
#print OrbitLoss.PairDiscriminant
#print OrbitLoss.IsolatedDiscriminant
#print Variation.QuadraticVolumeAt
#print Jets.VolumeTest
#print OrbitLoss.PairVolume
#print OrbitLoss.IsolatedVolume
#print Variation.orderQuotients

#check HodgeCommutant.mem_commutant_iff_hodge
#print axioms HodgeCommutant.mem_commutant_iff_hodge
#check HodgeCommutant.discriminant_eq
#print axioms HodgeCommutant.discriminant_eq
#check HodgeCommutant.discriminant_transport
#print axioms HodgeCommutant.discriminant_transport
#check Variation.endDiscriminant_eq
#print axioms Variation.endDiscriminant_eq
#check RationalAdvance.intrinsicHeight_of_exact_cert
#print axioms RationalAdvance.intrinsicHeight_of_exact_cert
#check Variation.intrinsicHeight_le_discriminant
#print axioms Variation.intrinsicHeight_le_discriminant
#check Variation.discriminant_le_intrinsicHeight
#print axioms Variation.discriminant_le_intrinsicHeight
#check Variation.finite_special_orderQuotients
#print axioms Variation.finite_special_orderQuotients
#check Variation.finite_optima_orderQuotients
#print axioms Variation.finite_optima_orderQuotients
#check Variation.finiteOptima_iff_discriminant
#print axioms Variation.finiteOptima_iff_discriminant
#check OrbitLoss.conjecture_iff_isolated_discriminant
#print axioms OrbitLoss.conjecture_iff_isolated_discriminant
#check Variation.quadratic_lieDenominator
#print axioms Variation.quadratic_lieDenominator
#check Variation.ArithmeticPatch.Representative.height_of_quadratic
#print axioms Variation.ArithmeticPatch.Representative.height_of_quadratic
#check OrbitLoss.conjecture_iff_quadratic_volume
#print axioms OrbitLoss.conjecture_iff_quadratic_volume
#print Legendre.Reciprocal.frozenDivisors
#print Variation.fullMonodromyDivisors
#print Variation.endOrder
#print Variation.boundedDiscriminant
#print Variation.FullMonodromyLie
#print Legendre.ModularValuation.SharedPole
#print Legendre.ModularValuation.CenteredCubic.locus
#check Variation.arithmeticSpecials_iff_orderRank
#print axioms Variation.arithmeticSpecials_iff_orderRank
#check Variation.conjugate_endOrder
#print axioms Variation.conjugate_endOrder
#check Variation.endOrder_rank_lt_of_drop
#print axioms Variation.endOrder_rank_lt_of_drop
#check HodgeCommutant.discriminant_dvd
#print axioms HodgeCommutant.discriminant_dvd
#check HodgeCommutant.projector_mem_span
#print axioms HodgeCommutant.projector_mem_span
#check Variation.uniform_discriminant_of_loops
#print axioms Variation.uniform_discriminant_of_loops
#check Variation.uniform_endDiscriminant_transfer
#print axioms Variation.uniform_endDiscriminant_transfer
#check Variation.finite_full_monodromy_discriminant
#print axioms Variation.finite_full_monodromy_discriminant
#check Variation.finite_full_monodromy_orderQuotients
#print axioms Variation.finite_full_monodromy_orderQuotients
#check Variation.count_full_monodromy_divisors
#print axioms Variation.count_full_monodromy_divisors
#check Legendre.Reciprocal.uncountable_frozenDivisors
#print axioms Legendre.Reciprocal.uncountable_frozenDivisors
#check Legendre.CM.TwoPoles.separation
#print axioms Legendre.CM.TwoPoles.separation
#check Legendre.ModularValuation.SharedPole.finite_triple
#print axioms Legendre.ModularValuation.SharedPole.finite_triple
#check Legendre.ModularValuation.CenteredCubic.exists_curve
#print axioms Legendre.ModularValuation.CenteredCubic.exists_curve
#check Legendre.ModularValuation.CenteredCubic.full_rank
#print axioms Legendre.ModularValuation.CenteredCubic.full_rank
#check Legendre.ModularValuation.CenteredCubic.finite_optima
#print axioms Legendre.ModularValuation.CenteredCubic.finite_optima

section
open HorizontalDimension

#print Locus
#print FlagLift
#print SolutionGraph.Normalized
#check exists_flagEquation
#check lift_bound
#print axioms lift_bound
#check period_graph
#print axioms period_graph
#check period_arc
#check plot_moving_loss
#print Witness
#check constant_at_optimal
#check optimal_exclusion
#check maximal_exclusion
#check optimal_strip_exclusion
#print axioms optimal_strip_exclusion
#check strip_projector
#print Represents
#check compact_optimal_points
#print axioms compact_optimal_points
#check compact_maximalDropsIn
#check lift_rank
#check JointGraph.rank_drop
#print BoundedRatios
#check compact_surface_samples
#check compact_surface_projectors
#print axioms compact_surface_projectors
#check Variation.StripChart.projector_cover
#print axioms Variation.StripChart.projector_cover
end

section
open ZilberPink.Coordinates.HorizontalDimension
open ZilberPink.ConjugateCount

#check JointGraph.marked_incidence_germ
#print FiberRank
#check FiberRank.count
#print Cuts.Relations
#check uniform_curve_count
#check compact_optimal_count
#print axioms compact_optimal_count
#print SubpowerCount
#check ZilberPink.Coordinates.ArcResolution.immersive_unit
#check MultiLog.compact
#check ZilberPink.Coordinates.ManyDisk.subpower_divisor
#check subpower_points
#check subpower_optima
#check subpower_period_optima
#check subpower_maximal_atypical
#print axioms subpower_optima
#print axioms subpower_maximal_atypical
section
open ZilberPink.Coordinates.LinearDegree
#print HasDegree
#check degree_spec
#check HasDegree.eq
#check degree_point
#check degree_on_open
#print DegreeCount
#check degree_optima
#check degree_period_optima
#check degree_maximal_atypical
#print axioms degree_optima
#print axioms degree_maximal_atypical
#check DegreeCount.intrinsic
#check DegreeCount.discriminant
end

#print ConjugateDrop
#print DegreeEstimate
#check finiteOptima_iff_conjugate_degree
#check ZilberPink.Coordinates.BKU.conjecture_iff_conjugate_degree
#print axioms ZilberPink.Coordinates.BKU.conjecture_iff_conjugate_degree
#check finite_elliptic_optimal_polynomial_height
#print ZilberPink.Legendre.HeckeExcess.Orbit.RepeatedIndexBound
#check ZilberPink.Legendre.HeckeExcess.Orbit.finite_optima_repeated_index_bound
#print axioms ZilberPink.Legendre.HeckeExcess.Orbit.finite_optima_repeated_index_bound
#check ZilberPink.Legendre.HeckeExcess.Orbit.finite_optima_repeated_polynomial_height
#print contained
#check compact_optima
#check compact_maximal_atypical
#print axioms compact_maximal_atypical
#check SubpowerCount.intrinsic
#check SubpowerCount.discriminant
#print ProjectiveHeightAtMost
#check compact_packet_complex
#check finite_chart_optimal
#check finite_elliptic_optimal_bounded_height
#print axioms finite_elliptic_optimal_bounded_height
#check finite_ternary_optimal_bounded_height
#check finite_optimal_bounded_invariants
#check finite_maximal_atypical_bounded_invariants
end

section
open ZilberPink.Legendre.HeckeExcess

#print ZilberPink.Legendre.CM.Correspondence
#check special_iff_hecke_component
#check ZilberPink.Legendre.CM.cm_packet
#print CMCount
#print BoxCount
#check CuspBox.box_count
#check finite_optimal_cm
#check andre_oort
#print axioms andre_oort
#check finite_maximal_special
#check finite_optima_defect_one
#check finite_optima_zero
#check finite_optima_moving_zero
#check finite_maximal_atypical_moving_zero
#print axioms finite_maximal_atypical_moving_zero
#check period_optima_pullback
#check numerical_pullback
#check bku_pullback
#check bku_finite_singular
#print axioms bku_pullback
end

/-! ## Isogeny classes in powers of the Legendre line -/

section
open ZilberPink.Legendre.HeckeExcess
#check class_monodromy
#check RelationBox.index_bound
#check finite_optimal_growth
#print axioms finite_optimal_growth
#check finite_complex_orbits
#check Orbit.allowed
#check Orbit.movingDefect
#check Orbit.Special
#check Orbit.modular_mordell_lang
#print axioms Orbit.modular_mordell_lang
#check Orbit.finite_maximal
#check Orbit.dense_iff_meets
#check Orbit.finite_optima_moving_one
#check Orbit.period_optima_pullback
#check Orbit.numerical_pullback
#check Orbit.bku_pullback
#check Orbit.bku_finite_singular
#print axioms Orbit.bku_pullback
#check finite_optimal_isolated_orbits_defined
#check finite_optimal_moving_orbits
#check residualLoss
#check finite_optimal_residual_one
#print axioms finite_optimal_residual_one
end

-- Geometry of the remaining finiteness problem.
section
open ZilberPink.Coordinates ZilberPink.Coordinates.HorizontalDimension
#check weak_density
#check Variation.stationary_rank_antitone
#check source_optima_subset_weak
#print Variation.DetectsMonodromy
#check Variation.exists_detecting_factors
#check Variation.DetectsMonodromy.special_cover
#check Variation.positive_bku_nondense
#check Variation.positive_proper_special_locus
#print axioms Variation.positive_proper_special_locus
#print FlatFamily.Realizes
#check FlatFamily.Realizes.period_component
#check finite_ranked_families
#print Variation.expectedZeroMaxima
#check finite_exact_tests
#check Variation.atypical_open_eq_period_zero
#check Variation.atypical_nondense_iff_algebraic_period_zero
#print SmoothPiece.periodZeroImages
#check Variation.period_zero_on_piece
#check Variation.finiteOptima_iff_period_zero
#print axioms Variation.finiteOptima_iff_period_zero
#check Variation.FiniteOptima.maximal_atypical
#check BKU.conjecture_iff_expected_zero
#print axioms BKU.conjecture_iff_expected_zero
#print Variation.commutingRank
#print Variation.CentralizerRankLE
#check Variation.finite_weak_optima_centralizer_one
#check Variation.ArithmeticSpecials.finite_optima_envelope_centralizer_one
#print axioms Variation.ArithmeticSpecials.finite_optima_envelope_centralizer_one
#check finite_flat_families
#check finite_source_families
#print axioms finite_source_families
#check compact_meeting_optima_closed
#check compact_meeting_maximal_atypical
#print axioms compact_meeting_maximal_atypical
#print Variation.CentralizerPreservesFlag
#check Variation.RestrictedFull.preservesFlag
#check Variation.finite_weak_optima_centralizer
#print axioms Variation.finite_weak_optima_centralizer
#check Variation.ArithmeticSpecials.exists_optimal_spread
#check Variation.ArithmeticSpecials.finite_selected_envelopes
#check Variation.ArithmeticSpecials.finite_optima_envelope_centralizer
#print axioms Variation.ArithmeticSpecials.finite_optima_envelope_centralizer
end

-- Legendre powers and the unresolved arithmetic cutoff.
section
open ZilberPink.Legendre.HeckeExcess.Orbit
#check bounds_of_arithmetic_projections
#check geometrically_generic
#print jClasses
#print ArithmeticJNonDensity
#check arithmetic_j_iff_polynomial
#check finite_iff_arithmetic_j
#print axioms finite_iff_arithmetic_j
#check finite_special_projections
#check power_height_of_growth
#check finite_optima_power_sum
#check finite_power_sum_pullback
#check maximal_atypical_power_sum
#print axioms maximal_atypical_power_sum
#check geometrically_generic_invariants
#print axioms geometrically_generic_invariants
#check weak_moving_index_bound
#check transcendental_index_bound
#print axioms transcendental_index_bound
#check finite_optima_repeated_growth
#check finite_pullback_optima_one_algebraic_relation
#print ResidualTuple
#print HasBoundedPair
#print ResidualIndexBound
#check finite_iff_residual_index
#print axioms finite_iff_residual_index
end

/-! ## Field automorphisms and the remaining arithmetic bounds -/

section
open ZilberPink.Coordinates ZilberPink.Coordinates.ModelConjugation

#check conjugate_dimensions
#print axioms ZilberPink.Coordinates.ModelConjugation.conjugate_dimensions
#check conjugate_weak_optima
#print DomainInvariant
#check invariant_filling
#print axioms ZilberPink.Coordinates.ModelConjugation.invariant_filling
#print RegularSource
#check invariant_source_sum
#print RegularFactors
#check RegularFactors.of_moving
#check RegularFactors.of_adjoint
#check regularFactors_sum
#check RegularFactors.invariant
#check SmallIdeals.invariant
#check invariant_ternary
#print LargeIdeal
#check DomainInvariant.finiteOptima_iff
#check BKU.conjecture_iff_remaining_arithmetic
#print axioms ZilberPink.Coordinates.BKU.conjecture_iff_remaining_arithmetic

#check orbit_of_countable
#print OrbitBound
#print OrbitCriterion
#check DomainInvariant.optimal_orbits
#check DomainInvariant.period_optimal_orbits
#check DomainInvariant.maximal_atypical_orbits
#print StableOrbitBound
#check conjecture_iff_orbit_bound
#print axioms ZilberPink.Coordinates.ModelConjugation.conjecture_iff_orbit_bound
end
