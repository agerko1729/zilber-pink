import ZilberPink.Spectrum.Origin.Dyadic
import ZilberPink.Spectrum.Heat.Comparison
import ZilberPink.Spectrum.Adelic.Measures
import ZilberPink.Spectrum.Coupling
import ZilberPink.Spectrum.CountLimit
import ZilberPink.GeneralSections.Finiteness
import ZilberPink.GeneralSections.Legendre
import ZilberPink.MovingPeriods.Isolated
import ZilberPink.ModularSections.Arithmetic
import ZilberPink.ModularSections.Examples
import ZilberPink.MovingPeriods.Lines
import ZilberPink.CompactCounts.Meeting
import ZilberPink.GlobalCounts.Weights
import ZilberPink.ModularIndices.Criterion
import ZilberPink.ModularIndices.Powers
import ZilberPink.AndreOort
import ZilberPink.BoundaryMatch.Cubic
import ZilberPink.BoundaryMatch.Variations
import ZilberPink.TraceCorrespondence.Ideals

/-!
# The statement, open estimates and proved cases

An axiom report is compatible with unproved mathematical hypotheses.
Read the types and the definitions below together. Audit.lean checks
the transitive axioms of the entire library.
-/

open ZilberPink ZilberPink.Coordinates

/-! ## The target -/

-- The general statement is a proposition. No unconditional proof is known here.
#print BKU.Conjecture
#print BKU.atypical
#print BKU.Dimensions
#print Variation.DomainLevel
#print Variation.pathSpecial
#print maximalMembers

/-! ## Equivalent estimates with open premises -/

-- The quantitative estimate is equivalent to the conjecture and remains open.
#check BKU.conjecture_iff_projectors
#print axioms BKU.conjecture_iff_projectors
#print PairProjector.ComplexEstimate
#print IrreducibleFactors.Factor
#print PairProjector.Bound
#print PointExcess.drops
#print PairProjector.Witness
#print GradingProjector.Cert

section
open ConjugateCount ModelConjugation
#print ConjugateDrop
#print DegreeEstimate
#print LargeIdeal
#check DomainInvariant.finiteOptima_iff
#check BKU.conjecture_iff_remaining_arithmetic
#print axioms ZilberPink.Coordinates.BKU.conjecture_iff_remaining_arithmetic
end

/-! ## Equivalent tests on a smooth base with one frozen fiber -/

#print ArithmeticSamples.Moving
#print BKU.OnlyPointDrops
#check BKU.conjecture_iff_isolated_moving_arithmetic
#print axioms BKU.conjecture_iff_isolated_moving_arithmetic
#check FrozenPower.density
#check SliceGain.smaller
#check BKU.power_not_onlyPointDrops
#print axioms FrozenPower.density
#print axioms SliceGain.smaller
#print FrozenOne.sharedRank
#print FrozenOne.SharedMotion
#print FrozenOne.reciprocal
#print BKU.transportPoints
#print Variation.InteriorEstimate
#print ConjugateCount.TransportFrom
#print BKU.AnchoredArithmetic

#check BKU.conjecture_iff_anchored_arithmetic
#print axioms ZilberPink.Coordinates.BKU.conjecture_iff_anchored_arithmetic

/-! ## Geometric finiteness and a special case of the full conjecture -/

#check Variation.finiteOptima_iff_period_zero
#print axioms Variation.finiteOptima_iff_period_zero
#check Variation.FiniteOptima.maximal_atypical
#check BKU.conjecture_iff_expected_zero
#check Variation.positive_bku_nondense
#check Variation.positive_proper_special_locus

#print Variation.MovingRigidity
#print Variation.MovingRigidAt
#check BKU.atypical_empty_of_full_moving
#print axioms ZilberPink.Coordinates.BKU.atypical_empty_of_full_moving
#check BKU.moving_near_full
#check Variation.MovingRigidity.period_optima
#check Variation.MovingRigidity.minimum_points

/-! ## Global estimates with a denominator cutoff -/

section
open ZilberPink.Coordinates.HorizontalDimension
open ZilberPink.ConjugateCount
open ZilberPink.Coordinates.LinearDegree
#check period_graph
#print axioms period_graph
#print SubpowerCount
#check subpower_optima
#print DegreeCount
#check degree_optima
#check degree_maximal_atypical
#print axioms degree_optima
#check finite_optimal_bounded_invariants
#check compact_meeting_maximal_atypical
#check Variation.finiteOptima_iff_discriminant
#print axioms Variation.finiteOptima_iff_discriminant
end

/-! ## Dimensions under field automorphisms -/

section
open ZilberPink.Coordinates ZilberPink.Coordinates.ModelConjugation

#check ZilberPink.Coordinates.ModelConjugation.conjugate_dimensions
#print axioms ZilberPink.Coordinates.ModelConjugation.conjugate_dimensions
#print DomainInvariant
#print RegularFactors
#check RegularFactors.invariant
#check SmallIdeals.invariant
#print ModelConjugation.FillingComparison
#check ModelConjugation.invariant_compared_sum
#check ZilberPink.Coordinates.ModelConjugation.FillingComparison.adjoin
#print axioms ZilberPink.Coordinates.ModelConjugation.FillingComparison.adjoin
#check ShortPower.MovingMatch.criterion
#check BKU.neat_line_small_ideals
#check ModelConjugation.SmallIdeals.unirational
#check ModelConjugation.SmallIdeals.criterion
end

/-! ## Results and remaining estimates on the modular line -/

section
open ZilberPink.Legendre.HeckeExcess
#print ZilberPink.Legendre.CM.Correspondence
#check andre_oort
#print axioms andre_oort
#check finite_optima_defect_one
#check bku_pullback
open ZilberPink.Legendre.HeckeExcess.Orbit
#check finite_optima_power_sum
#check maximal_atypical_power_sum
#print ResidualIndexBound
#check finite_iff_residual_index
#print axioms finite_iff_residual_index
end

/-! ## Modular curves near infinity -/

section
open Legendre.ModularValuation
#print Legendre.CM.Disk.LimitPair
#check Legendre.CM.Tate.correspondence
#check Legendre.CM.PoleLimits.Fiber.denominator_pairs
#check Legendre.CM.PoleLimits.Fiber.denominator_shared
#print BadPlacesCovered
#check finite_triple_of_one_pole
#print axioms finite_triple_of_one_pole
#check PairBoundary.finite
#print SharedPole
#check SharedPole.finite_triple
#print axioms SharedPole.finite_triple
#print ContactPole
#check ContactPole.finite_triple
#check CenteredCubic.component
#check CenteredCubic.finite_optima
end

/-! ## Very general curves and arbitrary fixed parts -/

section
open LinearDegree
#print VeryGeneral
#check VeryGeneral.avoid
#check VeryGeneral.realized
#print CurveSection
#print FiniteSection
#check linear_simple
#check quadratic_simple
#check quadratic_full_moving
#check quadratic_of_divisors
#check FrozenOne.PairSection.uniform_open
#check FrozenOne.TripleSection.uniform
#check FiniteSection.estimates
#check FiniteSection.with_fixed
#check FiniteSection.pullback
#check FiniteSection.maximal_atypical
#print axioms quadratic_simple
#print axioms FiniteSection.maximal_atypical
end

/-! ## Sections of arbitrary dimension -/

section
open LinearDegree FrozenOne
#print MovingBound
#print ManySection
#print FiniteOn
#check very_general_no_drop
#check Variation.numerical_pullback_empty_of_no_drop
#check many_obstruction
#check high_degree_moving
#check ManySection.frozen
#check ManySection.stationary
#check ManySection.bku
#check high_degree_of_finite_loss
#check FiniteOn.maximal_atypical
#print axioms high_degree_moving
#print axioms high_degree_of_finite_loss
#print axioms ManySection.bku
#print Legendre.HeckeExcess.Orbit.ClassSection
#check Legendre.HeckeExcess.Orbit.legendre_section_classes
#check Legendre.HeckeExcess.Orbit.independent_legendre_section
#print axioms Legendre.HeckeExcess.Orbit.independent_legendre_section
end

/-! ## Powers of linear forms as modular invariants -/

section
open Legendre.PowerSections
#print Rule
#print Rule.Fits
#check Rule.dimension
#check Rule.finite_drops
#check Rule.denominator
#check Rule.relative_denominator
#check Rule.dense_equality
#check Rule.moving_arithmetic
#check Legendre.PowerSections.examples
#print axioms Rule.finite_drops
#print axioms Rule.denominator
#print axioms Legendre.PowerSections.examples
end

/-! ## Dyadic traces on a fixed marked punctured line -/

-- The first group acts on a fixed line, even with transcendental
-- punctures. The uniform field criterion assumes orbit finiteness.
#print AffineLine.complexAction
#check RiemannCover.paired_invariant
#check RiemannCover.complex_of_pairs
#check RiemannCover.uniform_complex_field

-- These results prove finiteness for the specified variations.
#print Fuchsian.SpinSquare.Isotropic
#check Fuchsian.SpinSquare.complex_orbit_rank_le_two
#check Fuchsian.SpinSquare.uniform_complex_isotropic
#check Fuchsian.SpinSquare.complex_orbit_of_small_ideals
#print axioms Fuchsian.SpinSquare.complex_orbit_rank_le_two
#print axioms Fuchsian.SpinSquare.uniform_complex_isotropic
#print axioms Fuchsian.SpinSquare.complex_orbit_of_small_ideals

-- Over the algebraic numbers one also gets the two conclusions
-- for the moving Lie system.
#check Fuchsian.SpinSquare.uniform_isotropic_field
#check Fuchsian.SpinSquare.both_of_isotropic
#check Fuchsian.SpinSquare.both_of_small_ideals
#print axioms Fuchsian.SpinSquare.uniform_isotropic_field
#print axioms Fuchsian.SpinSquare.both_of_isotropic
#print axioms Fuchsian.SpinSquare.both_of_small_ideals

/-! ## Arithmetic tensor comparison -/

#check ZilberPink.Spectrum.Raw.blocked_iff
#print axioms ZilberPink.Spectrum.Raw.blocked_iff
#check ZilberPink.Spectrum.Tensor.extend_modular
#print axioms ZilberPink.Spectrum.Tensor.extend_modular
#check ZilberPink.Spectrum.Tensor.modular_interpolate
#print axioms ZilberPink.Spectrum.Tensor.modular_interpolate
#check ZilberPink.Spectrum.ModularFamily.extend
#print axioms ZilberPink.Spectrum.ModularFamily.extend
#check ZilberPink.Spectrum.Tensor.joint_convex
#print axioms ZilberPink.Spectrum.Tensor.joint_convex
#check ZilberPink.Spectrum.ModularFamily.minimal_on_normed
#print axioms ZilberPink.Spectrum.ModularFamily.minimal_on_normed
#check ZilberPink.Spectrum.exists_minimal_modular_line
#print axioms ZilberPink.Spectrum.exists_minimal_modular_line
#check ZilberPink.Spectrum.Tensor.complete_extension
#print axioms ZilberPink.Spectrum.Tensor.complete_extension
#check ZilberPink.Spectrum.ModularFamily.coupling
#print axioms ZilberPink.Spectrum.ModularFamily.coupling
#check ZilberPink.Spectrum.Fermion.crossing
#print axioms ZilberPink.Spectrum.Fermion.crossing
#check ZilberPink.Spectrum.SpectralFamily.hadamard_extension
#print axioms ZilberPink.Spectrum.SpectralFamily.hadamard_extension
#check ZilberPink.Spectrum.plane_iff_square
#print axioms ZilberPink.Spectrum.plane_iff_square
#check ZilberPink.Spectrum.minimal_plane_of_square
#print axioms ZilberPink.Spectrum.minimal_plane_of_square
#check ZilberPink.Spectrum.square_of_rational
#print axioms ZilberPink.Spectrum.square_of_rational
#check ZilberPink.Spectrum.plane_iff_comparison_fails
#print axioms ZilberPink.Spectrum.plane_iff_comparison_fails
#check ZilberPink.Spectrum.Placement.sector_limit
#print axioms ZilberPink.Spectrum.Placement.sector_limit
#check ZilberPink.Spectrum.Placement.value_limit
#print axioms ZilberPink.Spectrum.Placement.value_limit
#check ZilberPink.Spectrum.Placement.prices
#print axioms ZilberPink.Spectrum.Placement.prices

#check ZilberPink.Spectrum.Local.HeightExclusion
#check ZilberPink.Spectrum.Tensor.blocked_extend_iff
#print axioms ZilberPink.Spectrum.Tensor.blocked_extend_iff
#check ZilberPink.Spectrum.ModularFamily.extend_minimal
#print axioms ZilberPink.Spectrum.ModularFamily.extend_minimal
#check ZilberPink.Spectrum.plane_iff_rational_obstruction
#print axioms ZilberPink.Spectrum.plane_iff_rational_obstruction
#check ZilberPink.Spectrum.Local.envelope
#print axioms ZilberPink.Spectrum.Local.envelope
#check ZilberPink.Spectrum.Local.rate_le_iff_short
#print axioms ZilberPink.Spectrum.Local.rate_le_iff_short
#check ZilberPink.Spectrum.Local.product_distribution
#print axioms ZilberPink.Spectrum.Local.product_distribution
#check ZilberPink.Spectrum.Local.matrix_height
#print axioms ZilberPink.Spectrum.Local.matrix_height
#check ZilberPink.Spectrum.Adelic.stationary_bridges
#print axioms ZilberPink.Spectrum.Adelic.stationary_bridges
#check ZilberPink.Spectrum.Phase.bridge
#print axioms ZilberPink.Spectrum.Phase.bridge
#check ZilberPink.Spectrum.Adelic.AllBridges.matrix_mean
#print axioms ZilberPink.Spectrum.Adelic.AllBridges.matrix_mean
#check ZilberPink.Spectrum.Adelic.stationary_plane_iff
#print axioms ZilberPink.Spectrum.Adelic.stationary_plane_iff
#check ZilberPink.Spectrum.Adelic.stationary_comparison
#print axioms ZilberPink.Spectrum.Adelic.stationary_comparison
#check ZilberPink.Spectrum.Adelic.LocalExtension.stationary
#print axioms ZilberPink.Spectrum.Adelic.LocalExtension.stationary
#check ZilberPink.Spectrum.Adelic.Evaluation.logPrice_harmonic
#print axioms ZilberPink.Spectrum.Adelic.Evaluation.logPrice_harmonic
#check ZilberPink.Spectrum.Parity.label_price_height
#print axioms ZilberPink.Spectrum.Parity.label_price_height
#check ZilberPink.Spectrum.Parity.minimal_prices
#print axioms ZilberPink.Spectrum.Parity.minimal_prices
#check ZilberPink.Spectrum.Parity.SharpLabels.direct
#print axioms ZilberPink.Spectrum.Parity.SharpLabels.direct
#check ZilberPink.Spectrum.Code.information_width
#print axioms ZilberPink.Spectrum.Code.information_width
#check ZilberPink.Spectrum.Square.minimal_price_height
#print axioms ZilberPink.Spectrum.Square.minimal_price_height
#check ZilberPink.Spectrum.Square.price_plane_iff
#print axioms ZilberPink.Spectrum.Square.price_plane_iff
#check ZilberPink.Spectrum.Square.minimal_distribution
#print axioms ZilberPink.Spectrum.Square.minimal_distribution
#check ZilberPink.Spectrum.Square.lattice_estimates
#print axioms ZilberPink.Spectrum.Square.lattice_estimates
#check ZilberPink.Spectrum.Lift.transfer
#print axioms ZilberPink.Spectrum.Lift.transfer
#check ZilberPink.Spectrum.Local.matrix_prices
#print axioms ZilberPink.Spectrum.Local.matrix_prices
#check ZilberPink.Spectrum.Local.archPrice
#print axioms ZilberPink.Spectrum.Local.archPrice
#check ZilberPink.Spectrum.Local.archPrice_bound
#print axioms ZilberPink.Spectrum.Local.archPrice_bound

/-! ## Comparison and exact simulation on retained sites -/

#check ZilberPink.Spectrum.Bounded.log_approx
#print axioms ZilberPink.Spectrum.Bounded.log_approx
#check ZilberPink.Spectrum.Bounded.boundaryTest
#print axioms ZilberPink.Spectrum.Bounded.boundaryTest
#check ZilberPink.Spectrum.BoundaryTest.extract
#print axioms ZilberPink.Spectrum.BoundaryTest.extract
#check ZilberPink.Spectrum.Raw.chunk_simulation
#print axioms ZilberPink.Spectrum.Raw.chunk_simulation
#check ZilberPink.Spectrum.TileFamily.simulate
#print axioms ZilberPink.Spectrum.TileFamily.simulate
#check ZilberPink.Spectrum.Raw.gridSum_partition
#print axioms ZilberPink.Spectrum.Raw.gridSum_partition
#check ZilberPink.Spectrum.TileFamily.extract_array
#print axioms ZilberPink.Spectrum.TileFamily.extract_array
#check ZilberPink.Spectrum.LocalNorm.grid_discard_scale
#print axioms ZilberPink.Spectrum.LocalNorm.grid_discard_scale
#check ZilberPink.Spectrum.Adelic.Evaluation.hubLog_finite_iff
#print axioms ZilberPink.Spectrum.Adelic.Evaluation.hubLog_finite_iff
#check ZilberPink.Spectrum.Adelic.Evaluation.extendedVolume_harmonic
#print axioms ZilberPink.Spectrum.Adelic.Evaluation.extendedVolume_harmonic
#check ZilberPink.Spectrum.Adelic.Evaluation.hubLog_determinant
#print axioms ZilberPink.Spectrum.Adelic.Evaluation.hubLog_determinant
#check ZilberPink.Spectrum.Adelic.MatrixRun.fromPackets
#print axioms ZilberPink.Spectrum.Adelic.MatrixRun.fromPackets
#check ZilberPink.Spectrum.Adelic.MatrixRun.estimates
#print axioms ZilberPink.Spectrum.Adelic.MatrixRun.estimates
#check ZilberPink.Spectrum.Adelic.MatrixRun.select
#print axioms ZilberPink.Spectrum.Adelic.MatrixRun.select
#check ZilberPink.Spectrum.Adelic.MatrixRun.original_difference
#print axioms ZilberPink.Spectrum.Adelic.MatrixRun.original_difference
#check ZilberPink.CauchyGate.WireProgram.Cloud.scored_controls
#print axioms ZilberPink.CauchyGate.WireProgram.Cloud.scored_controls

/-! ## What is needed to compare two midpoint distances -/

#check ZilberPink.Spectrum.Presentation.Runs.select
#print axioms ZilberPink.Spectrum.Presentation.Runs.select
#check ZilberPink.Spectrum.Presentation.EndpointControl.tight
#print axioms ZilberPink.Spectrum.Presentation.EndpointControl.tight
#check ZilberPink.Spectrum.Presentation.Experiments.Compares.unpad
#print axioms ZilberPink.Spectrum.Presentation.Experiments.Compares.unpad

/-! ## Row actions at the neutral origin -/

#check ZilberPink.Spectrum.Presentation.Scales.origin_action
#print axioms ZilberPink.Spectrum.Presentation.Scales.origin_action
#check ZilberPink.Spectrum.Presentation.Scales.packet_stable
#print axioms ZilberPink.Spectrum.Presentation.Scales.packet_stable

/-! ## Comparison with one ungated product per place -/

#check ZilberPink.Spectrum.Presentation.Layout.reference_stable
#print axioms ZilberPink.Spectrum.Presentation.Layout.reference_stable
#check ZilberPink.Spectrum.Presentation.Experiments.Compares.gates
#print axioms ZilberPink.Spectrum.Presentation.Experiments.Compares.gates

/-! ## Comparison under bounds on the heated register and gates -/

#check ZilberPink.Spectrum.Presentation.Reference.estimate_of_heated
#print axioms ZilberPink.Spectrum.Presentation.Reference.estimate_of_heated
#check ZilberPink.Spectrum.Presentation.Experiments.Compares.of_bounds
#print axioms ZilberPink.Spectrum.Presentation.Experiments.Compares.of_bounds
#check ZilberPink.Spectrum.Presentation.Runs.distances
#print axioms ZilberPink.Spectrum.Presentation.Runs.distances

/-! ## Ideal tangent directions of the sampled dyadic programs -/

#check ZilberPink.Spectrum.Presentation.Scales.robust
#print axioms ZilberPink.Spectrum.Presentation.Scales.robust
#check ZilberPink.Spectrum.Presentation.Layout.marked_lower
#print axioms ZilberPink.Spectrum.Presentation.Layout.marked_lower
