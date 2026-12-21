import Lean.Util.CollectAxioms
import ZilberPink

/-!
# Report the claim and reject undeclared trust dependencies

Keep the hypothesis records visible. A theorem with an extra premise
can have the same axiom list as an unconditional theorem.
-/

#print ZilberPink.Coordinates.FullLieEstimates
#print ZilberPink.Coordinates.FullLieJetEstimates
#print ZilberPink.Coordinates.ModelObj.BoundaryComparison
#print ZilberPink.Coordinates.ModelObj.SectorComparison
#print ZilberPink.Coordinates.Variation.HasSectorGerms
#print ZilberPink.Coordinates.Variation.AffineGerms.InSector
#print ZilberPink.Coordinates.HolomorphicSector
#print ZilberPink.Coordinates.ProjectiveModel.SectorDecay
#print ZilberPink.Coordinates.Variation.AffineGerms
#print ZilberPink.DyadicOrbit.Measurements
#print ZilberPink.DyadicOrbit.SizeBounds
#print ZilberPink.DyadicOrbit.Action.Translates.Packets
#check ZilberPink.Coordinates.FullLieEstimates.arithmetic
#print axioms ZilberPink.Coordinates.FullLieEstimates.arithmetic
#check ZilberPink.Coordinates.FullLieEstimates.finiteOptima
#print axioms ZilberPink.Coordinates.FullLieEstimates.finiteOptima
#check ZilberPink.Coordinates.arithmeticFiniteness_of_jetEstimates
#print axioms ZilberPink.Coordinates.arithmeticFiniteness_of_jetEstimates
#check ZilberPink.Coordinates.arithmeticFiniteness_of_sectors
#print axioms ZilberPink.Coordinates.arithmeticFiniteness_of_sectors
#check ZilberPink.Coordinates.ModelObj.BoundaryComparison.finite_descent
#print axioms ZilberPink.Coordinates.ModelObj.BoundaryComparison.finite_descent
#check ZilberPink.Coordinates.ModelObj.SectorComparison.boundary
#print axioms ZilberPink.Coordinates.ModelObj.SectorComparison.boundary
#check ZilberPink.Coordinates.Jets.curve_test_pointGroup
#print axioms ZilberPink.Coordinates.Jets.curve_test_pointGroup
#check ZilberPink.Coordinates.Jets.vanishing_eq_bot_of_rank
#print axioms ZilberPink.Coordinates.Jets.vanishing_eq_bot_of_rank
#check ZilberPink.Coordinates.Jets.linearBound_of_rank
#print axioms ZilberPink.Coordinates.Jets.linearBound_of_rank
#check ZilberPink.Coordinates.PuncturedLine.bound_at_height
#print axioms ZilberPink.Coordinates.PuncturedLine.bound_at_height
#check ZilberPink.Coordinates.HalfplaneProduct.family_bound
#print axioms ZilberPink.Coordinates.HalfplaneProduct.family_bound
#check ZilberPink.Coordinates.HolomorphicSector.exists_lift
#print axioms ZilberPink.Coordinates.HolomorphicSector.exists_lift
#check ZilberPink.Coordinates.ProjectiveModel.baseSamples_move_of_power_scale
#print axioms ZilberPink.Coordinates.ProjectiveModel.baseSamples_move_of_power_scale
#check ZilberPink.Coordinates.ProjectiveModel.SeparatedTests.sector_depth
#print axioms ZilberPink.Coordinates.ProjectiveModel.SeparatedTests.sector_depth
#check ZilberPink.Coordinates.FixedPart.Layers.total_weil
#print axioms ZilberPink.Coordinates.FixedPart.Layers.total_weil
#check ZilberPink.Coordinates.Variation.HasDisplacedPatches.optima_eq_arithmetic
#print axioms ZilberPink.Coordinates.Variation.HasDisplacedPatches.optima_eq_arithmetic
#check ZilberPink.Coordinates.Variation.HasDisplacedPatches.arithmetic_finite_iff
#print axioms ZilberPink.Coordinates.Variation.HasDisplacedPatches.arithmetic_finite_iff
#check ZilberPink.Coordinates.Variation.HasDisplacedPatches.finite_descent_of_compact_input
#print axioms ZilberPink.Coordinates.Variation.HasDisplacedPatches.finite_descent_of_compact_input
#check ZilberPink.Coordinates.Variation.jetEstimates_iff_interiorEstimates
#print axioms ZilberPink.Coordinates.Variation.jetEstimates_iff_interiorEstimates
#check ZilberPink.Coordinates.Variation.ArithmeticPatch.Representative.uniform_of_rank
#print axioms ZilberPink.Coordinates.Variation.ArithmeticPatch.Representative.uniform_of_rank
#check ZilberPink.Coordinates.Variation.ArithmeticPatch.Representative.jetBounds_iff_displacedLie
#print axioms ZilberPink.Coordinates.Variation.ArithmeticPatch.Representative.jetBounds_iff_displacedLie
#check ZilberPink.Coordinates.Variation.sector_diagonal
#print axioms ZilberPink.Coordinates.Variation.sector_diagonal
#check ZilberPink.Coordinates.Variation.polynomial_intrinsicHeight
#print axioms ZilberPink.Coordinates.Variation.polynomial_intrinsicHeight
#check ZilberPink.Coordinates.Variation.sector_intrinsicHeight
#print axioms ZilberPink.Coordinates.Variation.sector_intrinsicHeight
#check ZilberPink.Coordinates.Variation.sector_transported_height
#print axioms ZilberPink.Coordinates.Variation.sector_transported_height
#check ZilberPink.Coordinates.Variation.exists_transported_reference
#print axioms ZilberPink.Coordinates.Variation.exists_transported_reference
#check ZilberPink.Coordinates.Variation.sector_sample
#print axioms ZilberPink.Coordinates.Variation.sector_sample
#check ZilberPink.Coordinates.Variation.HasSectorGerms.affineWithinPower
#print axioms ZilberPink.Coordinates.Variation.HasSectorGerms.affineWithinPower
#check ZilberPink.Coordinates.Jets.exists_rows
#print axioms ZilberPink.Coordinates.Jets.exists_rows
#check ZilberPink.Coordinates.Jets.Probe.low_matrix
#print axioms ZilberPink.Coordinates.Jets.Probe.low_matrix
#check ZilberPink.Coordinates.Variation.ArithmeticPatch.Representative.exists_low_jet_equations
#print axioms ZilberPink.Coordinates.Variation.ArithmeticPatch.Representative.exists_low_jet_equations
#check ZilberPink.Coordinates.Variation.ArithmeticPatch.Representative.jet_weight_eq
#print axioms ZilberPink.Coordinates.Variation.ArithmeticPatch.Representative.jet_weight_eq
#check ZilberPink.Coordinates.Variation.ArithmeticPatch.Representative.jet_weight_min
#print axioms ZilberPink.Coordinates.Variation.ArithmeticPatch.Representative.jet_weight_min
#check ZilberPink.Coordinates.Variation.ArithmeticPatch.Representative.hasJetBounds_iff_auxiliary
#print axioms ZilberPink.Coordinates.Variation.ArithmeticPatch.Representative.hasJetBounds_iff_auxiliary
#check ZilberPink.Coordinates.Variation.ArithmeticPatch.Representative.hasJetBounds_iff_nearby
#print axioms ZilberPink.Coordinates.Variation.ArithmeticPatch.Representative.hasJetBounds_iff_nearby
#check ZilberPink.Coordinates.Variation.finite_monodromy_of_virtually_solvable
#print axioms ZilberPink.Coordinates.Variation.finite_monodromy_of_virtually_solvable
#check ZilberPink.Coordinates.ProjectiveModel.constantPeriods_of_solvable_loops
#print axioms ZilberPink.Coordinates.ProjectiveModel.constantPeriods_of_solvable_loops
#check ZilberPink.Coordinates.AffineLine.constantPeriods_of_card_le_one
#print axioms ZilberPink.Coordinates.AffineLine.constantPeriods_of_card_le_one
#check ZilberPink.Coordinates.Variation.isClosed_orbitLocus_of_compact_match
#print axioms ZilberPink.Coordinates.Variation.isClosed_orbitLocus_of_compact_match
#check ZilberPink.Coordinates.Variation.domainGeometry_of_compact_match
#print axioms ZilberPink.Coordinates.Variation.domainGeometry_of_compact_match
#check ZilberPink.Coordinates.Variation.ConstantFiberPeriods.boundedComponents
#print axioms ZilberPink.Coordinates.Variation.ConstantFiberPeriods.boundedComponents
#check ZilberPink.Coordinates.Variation.domainGeometry_segre
#print axioms ZilberPink.Coordinates.Variation.domainGeometry_segre
#check ZilberPink.DyadicOrbit.Action.exists_translates
#print axioms ZilberPink.DyadicOrbit.Action.exists_translates
#check ZilberPink.DyadicOrbit.Action.exists_index
#print axioms ZilberPink.DyadicOrbit.Action.exists_index
#check ZilberPink.DyadicOrbit.Action.index_le_of_minor
#print axioms ZilberPink.DyadicOrbit.Action.index_le_of_minor
#check ZilberPink.DyadicOrbit.Action.index_le_of_killed
#print axioms ZilberPink.DyadicOrbit.Action.index_le_of_killed
#check ZilberPink.DyadicOrbit.MatrixRows.exists_quotient_equiv
#print axioms ZilberPink.DyadicOrbit.MatrixRows.exists_quotient_equiv
#check ZilberPink.DyadicOrbit.Action.Translates.band_bijective
#print axioms ZilberPink.DyadicOrbit.Action.Translates.band_bijective
#check ZilberPink.DyadicOrbit.Action.Translates.index_level_le
#print axioms ZilberPink.DyadicOrbit.Action.Translates.index_level_le
#check ZilberPink.DyadicOrbit.Action.Translates.wire_transport
#print axioms ZilberPink.DyadicOrbit.Action.Translates.wire_transport
#check ZilberPink.DyadicOrbit.Action.Translates.Packets.weight_add_index
#print axioms ZilberPink.DyadicOrbit.Action.Translates.Packets.weight_add_index
#check ZilberPink.DyadicOrbit.finiteMeasurements
#print axioms ZilberPink.DyadicOrbit.finiteMeasurements
#check ZilberPink.DyadicOrbit.Action.Translates.productModel_weight
#print axioms ZilberPink.DyadicOrbit.Action.Translates.productModel_weight
#check ZilberPink.Coordinates.Variation.genericLoops_index
#print axioms ZilberPink.Coordinates.Variation.genericLoops_index
#check ZilberPink.Coordinates.Variation.dyadicGroup_compact
#print axioms ZilberPink.Coordinates.Variation.dyadicGroup_compact
#check ZilberPink.Coordinates.Variation.dyadicMatrices_range
#print axioms ZilberPink.Coordinates.Variation.dyadicMatrices_range
#check ZilberPink.Coordinates.Variation.FullMonodromyLie.finiteLoops_equations
#print axioms ZilberPink.Coordinates.Variation.FullMonodromyLie.finiteLoops_equations
#check ZilberPink.Coordinates.Variation.FullMonodromyLie.dyadicGroup_equations
#print axioms ZilberPink.Coordinates.Variation.FullMonodromyLie.dyadicGroup_equations
#check ZilberPink.Coordinates.Variation.FullMonodromyLie.dyadic_quotient
#print axioms ZilberPink.Coordinates.Variation.FullMonodromyLie.dyadic_quotient
#check ZilberPink.Coordinates.Variation.FullMonodromyLie.finrank_dyadicGroup
#print axioms ZilberPink.Coordinates.Variation.FullMonodromyLie.finrank_dyadicGroup
#check ZilberPink.DyadicOrbit.MatrixRows.finrank_le_groupPolynomials
#print axioms ZilberPink.DyadicOrbit.MatrixRows.finrank_le_groupPolynomials
#check ZilberPink.DyadicOrbit.MatrixRows.linearBound_of_packets
#print axioms ZilberPink.DyadicOrbit.MatrixRows.linearBound_of_packets
#print ZilberPink.FiniteUnion
#print ZilberPink.Coordinates.AtypicalLocusConjecture
#print ZilberPink.Coordinates.BKU.SmallPullbacks
#print ZilberPink.Coordinates.ConstantGain.FrozenExample
#print ZilberPink.Coordinates.CutCurve.fiber
#print ZilberPink.Coordinates.JointCentralizer.Blocks
#print ZilberPink.Coordinates.JointCentralizer.RetainsMotion
#print ZilberPink.Coordinates.JointCentralizer.gain
#print ZilberPink.Coordinates.JointCentralizer.remainder
#print ZilberPink.Coordinates.JointCentralizer.remaining
#print ZilberPink.Coordinates.JointCentralizer.stationary
#print ZilberPink.Coordinates.PairLoss.directed
#print ZilberPink.Coordinates.PairProjector.LargePairBound
#print ZilberPink.Coordinates.PairProjector.OutsideBound
#print ZilberPink.Coordinates.PairProjector.OutsideWitness
#print ZilberPink.Coordinates.PairProjector.ResidualLargeEstimate
#print ZilberPink.Coordinates.PairProjector.smallFactors
#print ZilberPink.Coordinates.RankOneProducts.ExactPoints
#print ZilberPink.Coordinates.RankOneProducts.FillingPointTest
#print ZilberPink.Coordinates.RankOneProducts.Fills
#print ZilberPink.Coordinates.RankOneProducts.FillsOne
#print ZilberPink.Coordinates.RankOneProducts.FromPowers
#print ZilberPink.Coordinates.RankOneProducts.HasLegendre
#print ZilberPink.Coordinates.RankOneProducts.HasLegendre.family
#print ZilberPink.Coordinates.RankOneProducts.JointTest
#print ZilberPink.Coordinates.RankOneProducts.Origin
#print ZilberPink.Coordinates.RankOneProducts.PointPowers
#print ZilberPink.Coordinates.RankOneProducts.Separated
#print ZilberPink.Coordinates.RankOneProducts.ShortPointTest
#print ZilberPink.Coordinates.RankOneProducts.Source
#print ZilberPink.Coordinates.RankOneProducts.SweepChart
#print ZilberPink.Coordinates.RankOneProducts.SweepChart.parameter
#print ZilberPink.Coordinates.RankOneProducts.SweepChart.π
#print ZilberPink.Coordinates.RankOneProducts.SweepFamily
#print ZilberPink.Coordinates.RankOneProducts.SweepFamily.PointTest
#print ZilberPink.Coordinates.RankOneProducts.SweepFamily.Through
#print ZilberPink.Coordinates.RankOneProducts.ellipticEnd
#print ZilberPink.Coordinates.RankOneProducts.origins
#print ZilberPink.Coordinates.RankOneProducts.withLegendre
#print ZilberPink.Coordinates.RankZeroTorus.Fraction
#print ZilberPink.Coordinates.RankZeroTorus.Index
#print ZilberPink.Coordinates.RankZeroTorus.Index.aut
#print ZilberPink.Coordinates.RankZeroTorus.Index.factor
#print ZilberPink.Coordinates.RankZeroTorus.Index.frame
#print ZilberPink.Coordinates.RankZeroTorus.Index.move
#print ZilberPink.Coordinates.RankZeroTorus.Index.perm
#print ZilberPink.Coordinates.RankZeroTorus.orbit
#print ZilberPink.Coordinates.RankZeroTorus.origin
#print ZilberPink.Coordinates.RankZeroTorus.rationalCentral
#print ZilberPink.Coordinates.RelativeExcess.parameterGain
#print ZilberPink.Coordinates.ReturnLocus.Match
#print ZilberPink.Coordinates.ReturnLocus.cut
#print ZilberPink.Coordinates.Variation.restrictedMonodromyRank
#check ZilberPink.ComplexGerms.RegularAt.one_fills
#print axioms ZilberPink.ComplexGerms.RegularAt.one_fills
#check ZilberPink.Coordinates.BKU.Conjecture.large_residual
#print axioms ZilberPink.Coordinates.BKU.Conjecture.large_residual
#check ZilberPink.Coordinates.BKU.Conjecture.short_points
#print axioms ZilberPink.Coordinates.BKU.Conjecture.short_points
#check ZilberPink.Coordinates.BKU.iff_large_residual_of_realizations
#print axioms ZilberPink.Coordinates.BKU.iff_large_residual_of_realizations
#check ZilberPink.Coordinates.BKU.iff_large_residual_of_traces
#print axioms ZilberPink.Coordinates.BKU.iff_large_residual_of_traces
#check ZilberPink.Coordinates.BKU.smallPullbacks_iff
#print axioms ZilberPink.Coordinates.BKU.smallPullbacks_iff
#check ZilberPink.Coordinates.BKU.smallPullbacks_of_arithmetic
#print axioms ZilberPink.Coordinates.BKU.smallPullbacks_of_arithmetic
#check ZilberPink.Coordinates.ConstantGain.exists_frozenExample
#print axioms ZilberPink.Coordinates.ConstantGain.exists_frozenExample
#check ZilberPink.Coordinates.ConstantGain.exists_sharp_freeze
#print axioms ZilberPink.Coordinates.ConstantGain.exists_sharp_freeze
#check ZilberPink.Coordinates.ConstantGain.finiteOptima
#print axioms ZilberPink.Coordinates.ConstantGain.finiteOptima
#check ZilberPink.Coordinates.ConstantGain.finiteOptima_of_square
#print axioms ZilberPink.Coordinates.ConstantGain.finiteOptima_of_square
#check ZilberPink.Coordinates.ConstantGain.finite_points
#print axioms ZilberPink.Coordinates.ConstantGain.finite_points
#check ZilberPink.Coordinates.ConstantGain.freeze_arithmetic
#print axioms ZilberPink.Coordinates.ConstantGain.freeze_arithmetic
#check ZilberPink.Coordinates.ConstantGain.freeze_rank
#print axioms ZilberPink.Coordinates.ConstantGain.freeze_rank
#check ZilberPink.Coordinates.ConstantGain.gain_le_constant
#print axioms ZilberPink.Coordinates.ConstantGain.gain_le_constant
#check ZilberPink.Coordinates.ConstantGain.joint_gain_le
#print axioms ZilberPink.Coordinates.ConstantGain.joint_gain_le
#check ZilberPink.Coordinates.ConstantGain.joint_gain_le_constant
#print axioms ZilberPink.Coordinates.ConstantGain.joint_gain_le_constant
#check ZilberPink.Coordinates.ConstantGain.joint_increment_le
#print axioms ZilberPink.Coordinates.ConstantGain.joint_increment_le
#check ZilberPink.Coordinates.ConstantGain.joint_optima_eq_arithmetic
#print axioms ZilberPink.Coordinates.ConstantGain.joint_optima_eq_arithmetic
#check ZilberPink.Coordinates.ConstantGain.joint_representation
#print axioms ZilberPink.Coordinates.ConstantGain.joint_representation
#check ZilberPink.Coordinates.ConstantGain.legendre_frozenExample
#print axioms ZilberPink.Coordinates.ConstantGain.legendre_frozenExample
#check ZilberPink.Coordinates.ConstantGain.moving_square
#print axioms ZilberPink.Coordinates.ConstantGain.moving_square
#check ZilberPink.Coordinates.ConstantGain.oneArity
#print axioms ZilberPink.Coordinates.ConstantGain.oneArity
#check ZilberPink.Coordinates.ConstantGain.optima_of_gain_le_one
#print axioms ZilberPink.Coordinates.ConstantGain.optima_of_gain_le_one
#check ZilberPink.Coordinates.ConstantGain.powers_iff
#print axioms ZilberPink.Coordinates.ConstantGain.powers_iff
#check ZilberPink.Coordinates.ConstantGain.tuple_gain_le
#print axioms ZilberPink.Coordinates.ConstantGain.tuple_gain_le
#check ZilberPink.Coordinates.ConstantGain.value_lt
#print axioms ZilberPink.Coordinates.ConstantGain.value_lt
#check ZilberPink.Coordinates.CutCurve.closed_fiber
#print axioms ZilberPink.Coordinates.CutCurve.closed_fiber
#check ZilberPink.Coordinates.CutCurve.defined_fiber
#print axioms ZilberPink.Coordinates.CutCurve.defined_fiber
#check ZilberPink.Coordinates.CutCurve.exists_algebraic_projection
#print axioms ZilberPink.Coordinates.CutCurve.exists_algebraic_projection
#check ZilberPink.Coordinates.CutCurve.exists_component
#print axioms ZilberPink.Coordinates.CutCurve.exists_component
#check ZilberPink.Coordinates.CutCurve.exists_curve
#print axioms ZilberPink.Coordinates.CutCurve.exists_curve
#check ZilberPink.Coordinates.CutCurve.transverse_coordinates
#print axioms ZilberPink.Coordinates.CutCurve.transverse_coordinates
#check ZilberPink.Coordinates.JointCentralizer.block_rank_bounds
#print axioms ZilberPink.Coordinates.JointCentralizer.block_rank_bounds
#check ZilberPink.Coordinates.JointCentralizer.bound_factor
#print axioms ZilberPink.Coordinates.JointCentralizer.bound_factor
#check ZilberPink.Coordinates.JointCentralizer.centralizer_maps
#print axioms ZilberPink.Coordinates.JointCentralizer.centralizer_maps
#check ZilberPink.Coordinates.JointCentralizer.commute_blocks
#print axioms ZilberPink.Coordinates.JointCentralizer.commute_blocks
#check ZilberPink.Coordinates.JointCentralizer.defined_optimum_of_bound
#print axioms ZilberPink.Coordinates.JointCentralizer.defined_optimum_of_bound
#check ZilberPink.Coordinates.JointCentralizer.defined_special_mixed
#print axioms ZilberPink.Coordinates.JointCentralizer.defined_special_mixed
#check ZilberPink.Coordinates.JointCentralizer.gain_bound
#print axioms ZilberPink.Coordinates.JointCentralizer.gain_bound
#check ZilberPink.Coordinates.JointCentralizer.gain_bound_arithmetic
#print axioms ZilberPink.Coordinates.JointCentralizer.gain_bound_arithmetic
#check ZilberPink.Coordinates.JointCentralizer.gain_cons_le
#print axioms ZilberPink.Coordinates.JointCentralizer.gain_cons_le
#check ZilberPink.Coordinates.JointCentralizer.gain_eq_of_retained
#print axioms ZilberPink.Coordinates.JointCentralizer.gain_eq_of_retained
#check ZilberPink.Coordinates.JointCentralizer.gain_large
#print axioms ZilberPink.Coordinates.JointCentralizer.gain_large
#check ZilberPink.Coordinates.JointCentralizer.gain_mono
#print axioms ZilberPink.Coordinates.JointCentralizer.gain_mono
#check ZilberPink.Coordinates.JointCentralizer.gain_remaining
#print axioms ZilberPink.Coordinates.JointCentralizer.gain_remaining
#check ZilberPink.Coordinates.JointCentralizer.gain_stationary
#print axioms ZilberPink.Coordinates.JointCentralizer.gain_stationary
#check ZilberPink.Coordinates.JointCentralizer.gain_zero_mixed
#print axioms ZilberPink.Coordinates.JointCentralizer.gain_zero_mixed
#check ZilberPink.Coordinates.JointCentralizer.generic_blocks
#print axioms ZilberPink.Coordinates.JointCentralizer.generic_blocks
#check ZilberPink.Coordinates.JointCentralizer.increment_eq
#print axioms ZilberPink.Coordinates.JointCentralizer.increment_eq
#check ZilberPink.Coordinates.JointCentralizer.lower
#print axioms ZilberPink.Coordinates.JointCentralizer.lower
#check ZilberPink.Coordinates.JointCentralizer.mem_remaining
#print axioms ZilberPink.Coordinates.JointCentralizer.mem_remaining
#check ZilberPink.Coordinates.JointCentralizer.mem_stationary
#print axioms ZilberPink.Coordinates.JointCentralizer.mem_stationary
#check ZilberPink.Coordinates.JointCentralizer.optimum_remaining
#print axioms ZilberPink.Coordinates.JointCentralizer.optimum_remaining
#check ZilberPink.Coordinates.JointCentralizer.optimum_retained
#print axioms ZilberPink.Coordinates.JointCentralizer.optimum_retained
#check ZilberPink.Coordinates.JointCentralizer.optimum_stationary
#print axioms ZilberPink.Coordinates.JointCentralizer.optimum_stationary
#check ZilberPink.Coordinates.JointCentralizer.period_zero_of_remaining
#print axioms ZilberPink.Coordinates.JointCentralizer.period_zero_of_remaining
#check ZilberPink.Coordinates.JointCentralizer.rank_bounds
#print axioms ZilberPink.Coordinates.JointCentralizer.rank_bounds
#check ZilberPink.Coordinates.JointCentralizer.remainder_nonneg
#print axioms ZilberPink.Coordinates.JointCentralizer.remainder_nonneg
#check ZilberPink.Coordinates.JointCentralizer.remaining_stationary
#print axioms ZilberPink.Coordinates.JointCentralizer.remaining_stationary
#check ZilberPink.Coordinates.JointCentralizer.residual_empty_of_remainders
#print axioms ZilberPink.Coordinates.JointCentralizer.residual_empty_of_remainders
#check ZilberPink.Coordinates.JointCentralizer.residual_gain
#print axioms ZilberPink.Coordinates.JointCentralizer.residual_gain
#check ZilberPink.Coordinates.JointCentralizer.residual_remaining_loss
#print axioms ZilberPink.Coordinates.JointCentralizer.residual_remaining_loss
#check ZilberPink.Coordinates.JointCentralizer.residual_remaining_pair
#print axioms ZilberPink.Coordinates.JointCentralizer.residual_remaining_pair
#check ZilberPink.Coordinates.JointCentralizer.special_defined_iff
#print axioms ZilberPink.Coordinates.JointCentralizer.special_defined_iff
#check ZilberPink.Coordinates.JointCentralizer.stationary_period
#print axioms ZilberPink.Coordinates.JointCentralizer.stationary_period
#check ZilberPink.Coordinates.JointCentralizer.upper
#print axioms ZilberPink.Coordinates.JointCentralizer.upper
#check ZilberPink.Coordinates.PairLoss.directed_anti
#print axioms ZilberPink.Coordinates.PairLoss.directed_anti
#check ZilberPink.Coordinates.PairLoss.directed_le_pair
#print axioms ZilberPink.Coordinates.PairLoss.directed_le_pair
#check ZilberPink.Coordinates.PairLoss.directed_nonneg
#print axioms ZilberPink.Coordinates.PairLoss.directed_nonneg
#check ZilberPink.Coordinates.PairLoss.exists_pair_of_relative_loss
#print axioms ZilberPink.Coordinates.PairLoss.exists_pair_of_relative_loss
#check ZilberPink.Coordinates.PairLoss.relative_le_pairs
#print axioms ZilberPink.Coordinates.PairLoss.relative_le_pairs
#check ZilberPink.Coordinates.PairLoss.residual_enlargement_pairs
#print axioms ZilberPink.Coordinates.PairLoss.residual_enlargement_pairs
#check ZilberPink.Coordinates.PairLoss.residual_two
#print axioms ZilberPink.Coordinates.PairLoss.residual_two
#check ZilberPink.Coordinates.PairProjector.LargePairBound.bound
#print axioms ZilberPink.Coordinates.PairProjector.LargePairBound.bound
#check ZilberPink.Coordinates.PairProjector.OutsideBound.bound
#print axioms ZilberPink.Coordinates.PairProjector.OutsideBound.bound
#check ZilberPink.Coordinates.PairProjector.OutsideBound.large
#print axioms ZilberPink.Coordinates.PairProjector.OutsideBound.large
#check ZilberPink.Coordinates.PairProjector.OutsideWitness.mono
#print axioms ZilberPink.Coordinates.PairProjector.OutsideWitness.mono
#check ZilberPink.Coordinates.PairProjector.OutsideWitness.pair
#print axioms ZilberPink.Coordinates.PairProjector.OutsideWitness.pair
#check ZilberPink.Coordinates.PairProjector.ResidualLargeEstimate.residual
#print axioms ZilberPink.Coordinates.PairProjector.ResidualLargeEstimate.residual
#check ZilberPink.Coordinates.PairProjector.exceptional_empty_of_small
#print axioms ZilberPink.Coordinates.PairProjector.exceptional_empty_of_small
#check ZilberPink.Coordinates.PairProjector.mem_smallFactors
#print axioms ZilberPink.Coordinates.PairProjector.mem_smallFactors
#check ZilberPink.Coordinates.PairProjector.outside_of_enlargement
#print axioms ZilberPink.Coordinates.PairProjector.outside_of_enlargement
#check ZilberPink.Coordinates.PairProjector.outside_of_finite
#print axioms ZilberPink.Coordinates.PairProjector.outside_of_finite
#check ZilberPink.Coordinates.PairProjector.outside_of_rationalPointTest
#print axioms ZilberPink.Coordinates.PairProjector.outside_of_rationalPointTest
#check ZilberPink.Coordinates.PairProjector.rational_iff_large_residual
#print axioms ZilberPink.Coordinates.PairProjector.rational_iff_large_residual
#check ZilberPink.Coordinates.PairProjector.residual_empty_of_small_gap
#print axioms ZilberPink.Coordinates.PairProjector.residual_empty_of_small_gap
#check ZilberPink.Coordinates.PairProjector.residual_large_pair
#print axioms ZilberPink.Coordinates.PairProjector.residual_large_pair
#check ZilberPink.Coordinates.PairProjector.residual_small_loss
#print axioms ZilberPink.Coordinates.PairProjector.residual_small_loss
#check ZilberPink.Coordinates.PairProjector.smallFactors_subset
#print axioms ZilberPink.Coordinates.PairProjector.smallFactors_subset
#check ZilberPink.Coordinates.PairProjector.small_representation
#print axioms ZilberPink.Coordinates.PairProjector.small_representation
#check ZilberPink.Coordinates.PairProjector.small_specials
#print axioms ZilberPink.Coordinates.PairProjector.small_specials
#check ZilberPink.Coordinates.Polarized.algebraic_grade_of_rank_zero
#print axioms ZilberPink.Coordinates.Polarized.algebraic_grade_of_rank_zero
#check ZilberPink.Coordinates.Polarized.commute_grade_of_rank_zero
#print axioms ZilberPink.Coordinates.Polarized.commute_grade_of_rank_zero
#check ZilberPink.Coordinates.Polarized.commute_grade_pointGroup_of_rank_zero
#print axioms ZilberPink.Coordinates.Polarized.commute_grade_pointGroup_of_rank_zero
#check ZilberPink.Coordinates.Polarized.commute_pointGroup_of_rank_zero
#print axioms ZilberPink.Coordinates.Polarized.commute_pointGroup_of_rank_zero
#check ZilberPink.Coordinates.Polarized.exists_noncentral_rational
#print axioms ZilberPink.Coordinates.Polarized.exists_noncentral_rational
#check ZilberPink.Coordinates.Polarized.frameClosure_rationalCentral
#print axioms ZilberPink.Coordinates.Polarized.frameClosure_rationalCentral
#check ZilberPink.Coordinates.Polarized.frameClosure_rational_pointGroup
#print axioms ZilberPink.Coordinates.Polarized.frameClosure_rational_pointGroup
#check ZilberPink.Coordinates.Polarized.step_eq_of_rank_zero
#print axioms ZilberPink.Coordinates.Polarized.step_eq_of_rank_zero
#check ZilberPink.Coordinates.RankOneProducts.FillingPointTest.short
#print axioms ZilberPink.Coordinates.RankOneProducts.FillingPointTest.short
#check ZilberPink.Coordinates.RankOneProducts.Fills.product
#print axioms ZilberPink.Coordinates.RankOneProducts.Fills.product
#check ZilberPink.Coordinates.RankOneProducts.FillsOne.pullback
#print axioms ZilberPink.Coordinates.RankOneProducts.FillsOne.pullback
#check ZilberPink.Coordinates.RankOneProducts.HasLegendre.arithmeticPowers
#print axioms ZilberPink.Coordinates.RankOneProducts.HasLegendre.arithmeticPowers
#check ZilberPink.Coordinates.RankOneProducts.Origin.adjoint
#print axioms ZilberPink.Coordinates.RankOneProducts.Origin.adjoint
#check ZilberPink.Coordinates.RankOneProducts.Origin.of_full
#print axioms ZilberPink.Coordinates.RankOneProducts.Origin.of_full
#check ZilberPink.Coordinates.RankOneProducts.Origin.pull
#print axioms ZilberPink.Coordinates.RankOneProducts.Origin.pull
#check ZilberPink.Coordinates.RankOneProducts.Origin.self
#print axioms ZilberPink.Coordinates.RankOneProducts.Origin.self
#check ZilberPink.Coordinates.RankOneProducts.Origin.small
#print axioms ZilberPink.Coordinates.RankOneProducts.Origin.small
#check ZilberPink.Coordinates.RankOneProducts.Origin.source
#print axioms ZilberPink.Coordinates.RankOneProducts.Origin.source
#check ZilberPink.Coordinates.RankOneProducts.PointPowers.family
#print axioms ZilberPink.Coordinates.RankOneProducts.PointPowers.family
#check ZilberPink.Coordinates.RankOneProducts.Separated.finiteOptima_of_square
#print axioms ZilberPink.Coordinates.RankOneProducts.Separated.finiteOptima_of_square
#check ZilberPink.Coordinates.RankOneProducts.Separated.iff_pointPowers
#print axioms ZilberPink.Coordinates.RankOneProducts.Separated.iff_pointPowers
#check ZilberPink.Coordinates.RankOneProducts.Separated.joint_of_points
#print axioms ZilberPink.Coordinates.RankOneProducts.Separated.joint_of_points
#check ZilberPink.Coordinates.RankOneProducts.Separated.of_list
#print axioms ZilberPink.Coordinates.RankOneProducts.Separated.of_list
#check ZilberPink.Coordinates.RankOneProducts.Separated.of_origins
#print axioms ZilberPink.Coordinates.RankOneProducts.Separated.of_origins
#check ZilberPink.Coordinates.RankOneProducts.Separated.of_small
#print axioms ZilberPink.Coordinates.RankOneProducts.Separated.of_small
#check ZilberPink.Coordinates.RankOneProducts.Separated.plus_fixed
#print axioms ZilberPink.Coordinates.RankOneProducts.Separated.plus_fixed
#check ZilberPink.Coordinates.RankOneProducts.Separated.plus_origin
#print axioms ZilberPink.Coordinates.RankOneProducts.Separated.plus_origin
#check ZilberPink.Coordinates.RankOneProducts.Separated.powers_iff
#print axioms ZilberPink.Coordinates.RankOneProducts.Separated.powers_iff
#check ZilberPink.Coordinates.RankOneProducts.ShortPointTest.bound
#print axioms ZilberPink.Coordinates.RankOneProducts.ShortPointTest.bound
#check ZilberPink.Coordinates.RankOneProducts.ShortPointTest.exact_origin
#print axioms ZilberPink.Coordinates.RankOneProducts.ShortPointTest.exact_origin
#check ZilberPink.Coordinates.RankOneProducts.ShortPointTest.finiteOptima
#print axioms ZilberPink.Coordinates.RankOneProducts.ShortPointTest.finiteOptima
#check ZilberPink.Coordinates.RankOneProducts.Source.pair
#print axioms ZilberPink.Coordinates.RankOneProducts.Source.pair
#check ZilberPink.Coordinates.RankOneProducts.Source.pull
#print axioms ZilberPink.Coordinates.RankOneProducts.Source.pull
#check ZilberPink.Coordinates.RankOneProducts.Source.self
#print axioms ZilberPink.Coordinates.RankOneProducts.Source.self
#check ZilberPink.Coordinates.RankOneProducts.SweepChart.coord_act
#print axioms ZilberPink.Coordinates.RankOneProducts.SweepChart.coord_act
#check ZilberPink.Coordinates.RankOneProducts.SweepChart.cut_ne
#print axioms ZilberPink.Coordinates.RankOneProducts.SweepChart.cut_ne
#check ZilberPink.Coordinates.RankOneProducts.SweepChart.detector
#print axioms ZilberPink.Coordinates.RankOneProducts.SweepChart.detector
#check ZilberPink.Coordinates.RankOneProducts.SweepChart.exists_varies
#print axioms ZilberPink.Coordinates.RankOneProducts.SweepChart.exists_varies
#check ZilberPink.Coordinates.RankOneProducts.SweepChart.letter_eq
#print axioms ZilberPink.Coordinates.RankOneProducts.SweepChart.letter_eq
#check ZilberPink.Coordinates.RankOneProducts.SweepChart.parameter_act
#print axioms ZilberPink.Coordinates.RankOneProducts.SweepChart.parameter_act
#check ZilberPink.Coordinates.RankOneProducts.SweepChart.parameter_coord
#print axioms ZilberPink.Coordinates.RankOneProducts.SweepChart.parameter_coord
#check ZilberPink.Coordinates.RankOneProducts.SweepChart.parameter_regular
#print axioms ZilberPink.Coordinates.RankOneProducts.SweepChart.parameter_regular
#check ZilberPink.Coordinates.RankOneProducts.SweepChart.parameter_varies
#print axioms ZilberPink.Coordinates.RankOneProducts.SweepChart.parameter_varies
#check ZilberPink.Coordinates.RankOneProducts.SweepChart.regular
#print axioms ZilberPink.Coordinates.RankOneProducts.SweepChart.regular
#check ZilberPink.Coordinates.RankOneProducts.SweepFamily.PointTest.competitors
#print axioms ZilberPink.Coordinates.RankOneProducts.SweepFamily.PointTest.competitors
#check ZilberPink.Coordinates.RankOneProducts.SweepFamily.PointTest.through
#print axioms ZilberPink.Coordinates.RankOneProducts.SweepFamily.PointTest.through
#check ZilberPink.Coordinates.RankOneProducts.SweepFamily.Through.bound_succ
#print axioms ZilberPink.Coordinates.RankOneProducts.SweepFamily.Through.bound_succ
#check ZilberPink.Coordinates.RankOneProducts.adjoint_list
#print axioms ZilberPink.Coordinates.RankOneProducts.adjoint_list
#check ZilberPink.Coordinates.RankOneProducts.classify_divisor
#print axioms ZilberPink.Coordinates.RankOneProducts.classify_divisor
#check ZilberPink.Coordinates.RankOneProducts.domain_adjoint_list
#print axioms ZilberPink.Coordinates.RankOneProducts.domain_adjoint_list
#check ZilberPink.Coordinates.RankOneProducts.domain_le_length
#print axioms ZilberPink.Coordinates.RankOneProducts.domain_le_length
#check ZilberPink.Coordinates.RankOneProducts.elliptic_origin
#print axioms ZilberPink.Coordinates.RankOneProducts.elliptic_origin
#check ZilberPink.Coordinates.RankOneProducts.exists_filling_graph
#print axioms ZilberPink.Coordinates.RankOneProducts.exists_filling_graph
#check ZilberPink.Coordinates.RankOneProducts.exists_filling_list
#print axioms ZilberPink.Coordinates.RankOneProducts.exists_filling_list
#check ZilberPink.Coordinates.RankOneProducts.exists_independent_list
#print axioms ZilberPink.Coordinates.RankOneProducts.exists_independent_list
#check ZilberPink.Coordinates.RankOneProducts.exists_sweepChart
#print axioms ZilberPink.Coordinates.RankOneProducts.exists_sweepChart
#check ZilberPink.Coordinates.RankOneProducts.external_sources
#print axioms ZilberPink.Coordinates.RankOneProducts.external_sources
#check ZilberPink.Coordinates.RankOneProducts.filling_of_monodromy
#print axioms ZilberPink.Coordinates.RankOneProducts.filling_of_monodromy
#check ZilberPink.Coordinates.RankOneProducts.filling_powers
#print axioms ZilberPink.Coordinates.RankOneProducts.filling_powers
#check ZilberPink.Coordinates.RankOneProducts.filling_specials
#print axioms ZilberPink.Coordinates.RankOneProducts.filling_specials
#check ZilberPink.Coordinates.RankOneProducts.filling_square
#print axioms ZilberPink.Coordinates.RankOneProducts.filling_square
#check ZilberPink.Coordinates.RankOneProducts.finite_of_joint
#print axioms ZilberPink.Coordinates.RankOneProducts.finite_of_joint
#check ZilberPink.Coordinates.RankOneProducts.finite_of_legendre_points
#print axioms ZilberPink.Coordinates.RankOneProducts.finite_of_legendre_points
#check ZilberPink.Coordinates.RankOneProducts.full_descent
#print axioms ZilberPink.Coordinates.RankOneProducts.full_descent
#check ZilberPink.Coordinates.RankOneProducts.jointTest_iff_filling_points
#print axioms ZilberPink.Coordinates.RankOneProducts.jointTest_iff_filling_points
#check ZilberPink.Coordinates.RankOneProducts.jointTest_iff_finite_lists
#print axioms ZilberPink.Coordinates.RankOneProducts.jointTest_iff_finite_lists
#check ZilberPink.Coordinates.RankOneProducts.jointTest_iff_origin_points
#print axioms ZilberPink.Coordinates.RankOneProducts.jointTest_iff_origin_points
#check ZilberPink.Coordinates.RankOneProducts.jointTest_iff_short_points
#print axioms ZilberPink.Coordinates.RankOneProducts.jointTest_iff_short_points
#check ZilberPink.Coordinates.RankOneProducts.joint_adjoint_iff
#print axioms ZilberPink.Coordinates.RankOneProducts.joint_adjoint_iff
#check ZilberPink.Coordinates.RankOneProducts.joint_of_legendre_points
#print axioms ZilberPink.Coordinates.RankOneProducts.joint_of_legendre_points
#check ZilberPink.Coordinates.RankOneProducts.joint_of_origin_points
#print axioms ZilberPink.Coordinates.RankOneProducts.joint_of_origin_points
#check ZilberPink.Coordinates.RankOneProducts.joint_of_withLegendre
#print axioms ZilberPink.Coordinates.RankOneProducts.joint_of_withLegendre
#check ZilberPink.Coordinates.RankOneProducts.letter_eq_pull
#print axioms ZilberPink.Coordinates.RankOneProducts.letter_eq_pull
#check ZilberPink.Coordinates.RankOneProducts.list_powers
#print axioms ZilberPink.Coordinates.RankOneProducts.list_powers
#check ZilberPink.Coordinates.RankOneProducts.list_specials
#print axioms ZilberPink.Coordinates.RankOneProducts.list_specials
#check ZilberPink.Coordinates.RankOneProducts.list_square
#print axioms ZilberPink.Coordinates.RankOneProducts.list_square
#check ZilberPink.Coordinates.RankOneProducts.origin_powers
#print axioms ZilberPink.Coordinates.RankOneProducts.origin_powers
#check ZilberPink.Coordinates.RankOneProducts.origin_specials
#print axioms ZilberPink.Coordinates.RankOneProducts.origin_specials
#check ZilberPink.Coordinates.RankOneProducts.origin_square
#print axioms ZilberPink.Coordinates.RankOneProducts.origin_square
#check ZilberPink.Coordinates.RankOneProducts.pointPowers_of_joint
#print axioms ZilberPink.Coordinates.RankOneProducts.pointPowers_of_joint
#check ZilberPink.Coordinates.RankOneProducts.power_sources
#print axioms ZilberPink.Coordinates.RankOneProducts.power_sources
#check ZilberPink.Coordinates.RankOneProducts.pullbacks_specials
#print axioms ZilberPink.Coordinates.RankOneProducts.pullbacks_specials
#check ZilberPink.Coordinates.RankOneProducts.rank_cons_le
#print axioms ZilberPink.Coordinates.RankOneProducts.rank_cons_le
#check ZilberPink.Coordinates.RankOneProducts.rank_eq_at_of_sublist
#print axioms ZilberPink.Coordinates.RankOneProducts.rank_eq_at_of_sublist
#check ZilberPink.Coordinates.RankOneProducts.small_powers_iff
#print axioms ZilberPink.Coordinates.RankOneProducts.small_powers_iff
#check ZilberPink.Coordinates.RankOneProducts.square_sources
#print axioms ZilberPink.Coordinates.RankOneProducts.square_sources
#check ZilberPink.Coordinates.RankOneProducts.withLegendre_iff_pointPowers
#print axioms ZilberPink.Coordinates.RankOneProducts.withLegendre_iff_pointPowers
#check ZilberPink.Coordinates.RankOneProducts.withLegendre_section
#print axioms ZilberPink.Coordinates.RankOneProducts.withLegendre_section
#check ZilberPink.Coordinates.RankOneProducts.withLegendre_separated
#print axioms ZilberPink.Coordinates.RankOneProducts.withLegendre_separated
#check ZilberPink.Coordinates.RankZeroTorus.Fraction.add
#print axioms ZilberPink.Coordinates.RankZeroTorus.Fraction.add
#check ZilberPink.Coordinates.RankZeroTorus.Fraction.const
#print axioms ZilberPink.Coordinates.RankZeroTorus.Fraction.const
#check ZilberPink.Coordinates.RankZeroTorus.Fraction.list_product
#print axioms ZilberPink.Coordinates.RankZeroTorus.Fraction.list_product
#check ZilberPink.Coordinates.RankZeroTorus.Fraction.mul
#print axioms ZilberPink.Coordinates.RankZeroTorus.Fraction.mul
#check ZilberPink.Coordinates.RankZeroTorus.Fraction.polynomial
#print axioms ZilberPink.Coordinates.RankZeroTorus.Fraction.polynomial
#check ZilberPink.Coordinates.RankZeroTorus.Fraction.split
#print axioms ZilberPink.Coordinates.RankZeroTorus.Fraction.split
#check ZilberPink.Coordinates.RankZeroTorus.Fraction.sum
#print axioms ZilberPink.Coordinates.RankZeroTorus.Fraction.sum
#check ZilberPink.Coordinates.RankZeroTorus.Fraction.zero_of_grid
#print axioms ZilberPink.Coordinates.RankZeroTorus.Fraction.zero_of_grid
#check ZilberPink.Coordinates.RankZeroTorus.Fraction.zpow
#print axioms ZilberPink.Coordinates.RankZeroTorus.Fraction.zpow
#check ZilberPink.Coordinates.RankZeroTorus.Index.basis
#print axioms ZilberPink.Coordinates.RankZeroTorus.Index.basis
#check ZilberPink.Coordinates.RankZeroTorus.Index.factor_map
#print axioms ZilberPink.Coordinates.RankZeroTorus.Index.factor_map
#check ZilberPink.Coordinates.RankZeroTorus.Index.factor_mem
#print axioms ZilberPink.Coordinates.RankZeroTorus.Index.factor_mem
#check ZilberPink.Coordinates.RankZeroTorus.Index.factor_one
#print axioms ZilberPink.Coordinates.RankZeroTorus.Index.factor_one
#check ZilberPink.Coordinates.RankZeroTorus.Index.grading
#print axioms ZilberPink.Coordinates.RankZeroTorus.Index.grading
#check ZilberPink.Coordinates.RankZeroTorus.commute_of_mem_closure
#print axioms ZilberPink.Coordinates.RankZeroTorus.commute_of_mem_closure
#check ZilberPink.Coordinates.RankZeroTorus.conjugate_commute
#print axioms ZilberPink.Coordinates.RankZeroTorus.conjugate_commute
#check ZilberPink.Coordinates.RankZeroTorus.finite_orbit
#print axioms ZilberPink.Coordinates.RankZeroTorus.finite_orbit
#check ZilberPink.Coordinates.RankZeroTorus.interpolate
#print axioms ZilberPink.Coordinates.RankZeroTorus.interpolate
#check ZilberPink.Coordinates.RankZeroTorus.intertwine_split
#print axioms ZilberPink.Coordinates.RankZeroTorus.intertwine_split
#check ZilberPink.Coordinates.RankZeroTorus.map_grade
#print axioms ZilberPink.Coordinates.RankZeroTorus.map_grade
#check ZilberPink.Coordinates.RankZeroTorus.norm_rational
#print axioms ZilberPink.Coordinates.RankZeroTorus.norm_rational
#check ZilberPink.Coordinates.RankZeroTorus.origin_factor
#print axioms ZilberPink.Coordinates.RankZeroTorus.origin_factor
#check ZilberPink.Coordinates.RankZeroTorus.rationalChange_of_fixed
#print axioms ZilberPink.Coordinates.RankZeroTorus.rationalChange_of_fixed
#check ZilberPink.Coordinates.RankZeroTorus.split_commute
#print axioms ZilberPink.Coordinates.RankZeroTorus.split_commute
#check ZilberPink.Coordinates.RankZeroTorus.split_eq
#print axioms ZilberPink.Coordinates.RankZeroTorus.split_eq
#check ZilberPink.Coordinates.RankZeroTorus.split_mem_closure
#print axioms ZilberPink.Coordinates.RankZeroTorus.split_mem_closure
#check ZilberPink.Coordinates.RationalChange.orbitFlags_matching
#print axioms ZilberPink.Coordinates.RationalChange.orbitFlags_matching
#check ZilberPink.Coordinates.RationalGroup.field_derivative_mem_lie
#print axioms ZilberPink.Coordinates.RationalGroup.field_derivative_mem_lie
#check ZilberPink.Coordinates.RelativeExcess.competitors_of_power
#print axioms ZilberPink.Coordinates.RelativeExcess.competitors_of_power
#check ZilberPink.Coordinates.RelativeExcess.exists_power_gain
#print axioms ZilberPink.Coordinates.RelativeExcess.exists_power_gain
#check ZilberPink.Coordinates.RelativeExcess.finiteOptima_of_power_gain
#print axioms ZilberPink.Coordinates.RelativeExcess.finiteOptima_of_power_gain
#check ZilberPink.Coordinates.RelativeExcess.finite_iff_gain_on_sites
#print axioms ZilberPink.Coordinates.RelativeExcess.finite_iff_gain_on_sites
#check ZilberPink.Coordinates.RelativeExcess.finite_meeting_of_power_gain
#print axioms ZilberPink.Coordinates.RelativeExcess.finite_meeting_of_power_gain
#check ZilberPink.Coordinates.RelativeExcess.finite_no_increase_of_power
#print axioms ZilberPink.Coordinates.RelativeExcess.finite_no_increase_of_power
#check ZilberPink.Coordinates.RelativeExcess.finite_of_growth_at_power
#print axioms ZilberPink.Coordinates.RelativeExcess.finite_of_growth_at_power
#check ZilberPink.Coordinates.RelativeExcess.finite_of_one_power
#print axioms ZilberPink.Coordinates.RelativeExcess.finite_of_one_power
#check ZilberPink.Coordinates.RelativeExcess.finite_slice_gain
#print axioms ZilberPink.Coordinates.RelativeExcess.finite_slice_gain
#check ZilberPink.Coordinates.RelativeExcess.gain_le_list
#print axioms ZilberPink.Coordinates.RelativeExcess.gain_le_list
#check ZilberPink.Coordinates.RelativeExcess.large_gain_of_infinite
#print axioms ZilberPink.Coordinates.RelativeExcess.large_gain_of_infinite
#check ZilberPink.Coordinates.RelativeExcess.slice_optimal
#print axioms ZilberPink.Coordinates.RelativeExcess.slice_optimal
#check ZilberPink.Coordinates.ReturnLocus.algebraic_diagonal_of_intersection
#print axioms ZilberPink.Coordinates.ReturnLocus.algebraic_diagonal_of_intersection
#check ZilberPink.Coordinates.ReturnLocus.algebraic_of_return
#print axioms ZilberPink.Coordinates.ReturnLocus.algebraic_of_return
#check ZilberPink.Coordinates.ReturnLocus.closed_matches
#print axioms ZilberPink.Coordinates.ReturnLocus.closed_matches
#check ZilberPink.Coordinates.ReturnLocus.commute_lie
#print axioms ZilberPink.Coordinates.ReturnLocus.commute_lie
#check ZilberPink.Coordinates.ReturnLocus.component_through
#print axioms ZilberPink.Coordinates.ReturnLocus.component_through
#check ZilberPink.Coordinates.ReturnLocus.dominant_on_curve
#print axioms ZilberPink.Coordinates.ReturnLocus.dominant_on_curve
#check ZilberPink.Coordinates.ReturnLocus.fixes_of_commute_grade
#print axioms ZilberPink.Coordinates.ReturnLocus.fixes_of_commute_grade
#check ZilberPink.Coordinates.ReturnLocus.generic_rank_le
#print axioms ZilberPink.Coordinates.ReturnLocus.generic_rank_le
#check ZilberPink.Coordinates.ReturnLocus.intertwines
#print axioms ZilberPink.Coordinates.ReturnLocus.intertwines
#check ZilberPink.Coordinates.ReturnLocus.rational_cut
#print axioms ZilberPink.Coordinates.ReturnLocus.rational_cut
#check ZilberPink.Coordinates.ReturnLocus.strict_transported
#print axioms ZilberPink.Coordinates.ReturnLocus.strict_transported
#check ZilberPink.Coordinates.Variation.BoundsArithmeticPoints.pullback
#print axioms ZilberPink.Coordinates.Variation.BoundsArithmeticPoints.pullback
#check ZilberPink.Coordinates.Variation.BoundsArithmeticPoints.representation
#print axioms ZilberPink.Coordinates.Variation.BoundsArithmeticPoints.representation
#check ZilberPink.Coordinates.Variation.LocalHodgeRepresentation.gain_le_of_representation
#print axioms ZilberPink.Coordinates.Variation.LocalHodgeRepresentation.gain_le_of_representation
#check ZilberPink.Coordinates.Variation.LocalHodgeRepresentation.residual_enlargement_loss
#print axioms ZilberPink.Coordinates.Variation.LocalHodgeRepresentation.residual_enlargement_loss
#check ZilberPink.Coordinates.Variation.algebraic_of_curve_domain_drop
#print axioms ZilberPink.Coordinates.Variation.algebraic_of_curve_domain_drop
#check ZilberPink.Coordinates.Variation.arithmetic_special_divisor_of_curves
#print axioms ZilberPink.Coordinates.Variation.arithmetic_special_divisor_of_curves
#check ZilberPink.Coordinates.Variation.arithmetic_specials_of_domain_le_one
#print axioms ZilberPink.Coordinates.Variation.arithmetic_specials_of_domain_le_one
#check ZilberPink.Coordinates.Variation.arithmetic_specials_of_low_rank
#print axioms ZilberPink.Coordinates.Variation.arithmetic_specials_of_low_rank
#check ZilberPink.Coordinates.Variation.directSum_envelope_gain
#print axioms ZilberPink.Coordinates.Variation.directSum_envelope_gain
#check ZilberPink.Coordinates.Variation.directSum_gain_sub_le
#print axioms ZilberPink.Coordinates.Variation.directSum_gain_sub_le
#check ZilberPink.Coordinates.Variation.directSum_normal_gain
#print axioms ZilberPink.Coordinates.Variation.directSum_normal_gain
#check ZilberPink.Coordinates.Variation.domain_normal_pullback
#print axioms ZilberPink.Coordinates.Variation.domain_normal_pullback
#check ZilberPink.Coordinates.Variation.exists_arithmetic_curve_drop
#print axioms ZilberPink.Coordinates.Variation.exists_arithmetic_curve_drop
#check ZilberPink.Coordinates.Variation.exists_arithmetic_curve_drop_avoiding
#print axioms ZilberPink.Coordinates.Variation.exists_arithmetic_curve_drop_avoiding
#check ZilberPink.Coordinates.Variation.exists_rational_return
#print axioms ZilberPink.Coordinates.Variation.exists_rational_return
#check ZilberPink.Coordinates.Variation.frequently_matching_of_return
#print axioms ZilberPink.Coordinates.Variation.frequently_matching_of_return
#check ZilberPink.Coordinates.Variation.generic_projections
#print axioms ZilberPink.Coordinates.Variation.generic_projections
#check ZilberPink.Coordinates.Variation.map_generic_lie
#print axioms ZilberPink.Coordinates.Variation.map_generic_lie
#check ZilberPink.Coordinates.Variation.monodromyOrbitRank_constant
#print axioms ZilberPink.Coordinates.Variation.monodromyOrbitRank_constant
#check ZilberPink.Coordinates.Variation.monodromyOrbitRank_le_of_dense_preimage
#print axioms ZilberPink.Coordinates.Variation.monodromyOrbitRank_le_of_dense_preimage
#check ZilberPink.Coordinates.Variation.monodromy_projections
#print axioms ZilberPink.Coordinates.Variation.monodromy_projections
#check ZilberPink.Coordinates.Variation.near_matching_of_return
#print axioms ZilberPink.Coordinates.Variation.near_matching_of_return
#check ZilberPink.Coordinates.Variation.orbitFromMonodromy_of_filling
#print axioms ZilberPink.Coordinates.Variation.orbitFromMonodromy_of_filling
#check ZilberPink.Coordinates.Variation.period_le_monodromyOrbitRank
#print axioms ZilberPink.Coordinates.Variation.period_le_monodromyOrbitRank
#check ZilberPink.Coordinates.Variation.productSpecials_of_one
#print axioms ZilberPink.Coordinates.Variation.productSpecials_of_one
#check ZilberPink.Coordinates.Variation.productSpecials_of_small
#print axioms ZilberPink.Coordinates.Variation.productSpecials_of_small
#check ZilberPink.Coordinates.Variation.productSum_domain_le
#print axioms ZilberPink.Coordinates.Variation.productSum_domain_le
#check ZilberPink.Coordinates.Variation.productSum_domain_left
#print axioms ZilberPink.Coordinates.Variation.productSum_domain_left
#check ZilberPink.Coordinates.Variation.productSum_domain_right
#print axioms ZilberPink.Coordinates.Variation.productSum_domain_right
#check ZilberPink.Coordinates.Variation.pullback_restrictedMonodromyRank
#print axioms ZilberPink.Coordinates.Variation.pullback_restrictedMonodromyRank
#check ZilberPink.Coordinates.Variation.restrictedMonodromyRank_bounds
#print axioms ZilberPink.Coordinates.Variation.restrictedMonodromyRank_bounds
#check ZilberPink.Coordinates.Variation.restrictedMonodromyRank_eq
#print axioms ZilberPink.Coordinates.Variation.restrictedMonodromyRank_eq
#check ZilberPink.Coordinates.Variation.restrictedMonodromyRank_of_simple_envelope
#print axioms ZilberPink.Coordinates.Variation.restrictedMonodromyRank_of_simple_envelope
#check ZilberPink.Coordinates.Variation.restrictedMonodromyRank_whole_of_simple
#print axioms ZilberPink.Coordinates.Variation.restrictedMonodromyRank_whole_of_simple
#check ZilberPink.Coordinates.field_derivative_grade
#print axioms ZilberPink.Coordinates.field_derivative_grade
#check ZilberPink.Coordinates.orbitFlags_filled
#print axioms ZilberPink.Coordinates.orbitFlags_filled
#check ZilberPink.Coordinates.Variation.rank_monodromy_sup_centralizer
#print axioms ZilberPink.Coordinates.Variation.rank_monodromy_sup_centralizer
#print ZilberPink.Coordinates.BKU.bothDominant
#print ZilberPink.Coordinates.BKU.curvesIn
#print ZilberPink.Coordinates.BKU.outsideCurves
#print ZilberPink.Coordinates.BKU.retainingDivisors
#print ZilberPink.Coordinates.Variation.FullSlices
#print ZilberPink.Coordinates.Variation.GenericSlices
#print ZilberPink.Coordinates.Variation.FiniteSlices
#print ZilberPink.Coordinates.Variation.curveLosses
#print ZilberPink.Coordinates.Variation.OrbitFromMonodromy
#print ZilberPink.CurveMatch.Respects
#print ZilberPink.CurveMatch.Segment
#print ZilberPink.CurveMatch.MovingSupport
#print ZilberPink.Fuchsian.CurveSymmetry.supportRank
#print ZilberPink.Coordinates.LineProduct.Axis
#print ZilberPink.Coordinates.LineProduct.Retains
#print ZilberPink.Coordinates.LineProduct.LargeMoving
#print ZilberPink.Coordinates.LineProduct.divisors
#print ZilberPink.Coordinates.LineProduct.doubleDrops
#print ZilberPink.Coordinates.LineProduct.ExceptPair
#print ZilberPink.Coordinates.CoupledLie.Comparison
#check ZilberPink.Coordinates.BKU.finite_divisors_of_period_drop
#print axioms ZilberPink.Coordinates.BKU.finite_divisors_of_period_drop
#check ZilberPink.Coordinates.BKU.finite_bothDominant_analytic
#print axioms ZilberPink.Coordinates.BKU.finite_bothDominant_analytic
#check ZilberPink.Coordinates.BKU.finite_bothDominant
#print axioms ZilberPink.Coordinates.BKU.finite_bothDominant
#check ZilberPink.Coordinates.BKU.mixed_product_divisors
#print axioms ZilberPink.Coordinates.BKU.mixed_product_divisors
#check ZilberPink.Coordinates.BKU.surface_maximal
#print axioms ZilberPink.Coordinates.BKU.surface_maximal
#check ZilberPink.Coordinates.BKU.finite_curves_iff_slices_analytic
#print axioms ZilberPink.Coordinates.BKU.finite_curves_iff_slices_analytic
#check ZilberPink.Coordinates.BKU.finite_curves_iff_slices
#print axioms ZilberPink.Coordinates.BKU.finite_curves_iff_slices
#check ZilberPink.Coordinates.BKU.finite_curves_iff_factors
#print axioms ZilberPink.Coordinates.BKU.finite_curves_iff_factors
#check ZilberPink.Coordinates.BKU.product_iff_points
#print axioms ZilberPink.Coordinates.BKU.product_iff_points
#check ZilberPink.Coordinates.Variation.loss_ge_two_of_image_defect_lt
#print axioms ZilberPink.Coordinates.Variation.loss_ge_two_of_image_defect_lt
#check ZilberPink.Coordinates.Variation.branch_curve_defect_iff
#print axioms ZilberPink.Coordinates.Variation.branch_curve_defect_iff
#check ZilberPink.Coordinates.Variation.branch_periods
#print axioms ZilberPink.Coordinates.Variation.branch_periods
#check ZilberPink.CurveMatch.arc
#print axioms ZilberPink.CurveMatch.arc
#check ZilberPink.CurveMatch.Segment.speed
#print axioms ZilberPink.CurveMatch.Segment.speed
#check ZilberPink.CurveMatch.segment_expr
#print axioms ZilberPink.CurveMatch.segment_expr
#check ZilberPink.CurveMatch.transfer
#print axioms ZilberPink.CurveMatch.transfer
#check ZilberPink.CurveMatch.respects_iff
#print axioms ZilberPink.CurveMatch.respects_iff
#check ZilberPink.CurveMatch.frame_ode
#print axioms ZilberPink.CurveMatch.frame_ode
#check ZilberPink.CurveMatch.solve_entry
#print axioms ZilberPink.CurveMatch.solve_entry
#check ZilberPink.CurveMatch.deform
#print axioms ZilberPink.CurveMatch.deform
#check ZilberPink.CurveMatch.transfer_tangent
#print axioms ZilberPink.CurveMatch.transfer_tangent
#check ZilberPink.CurveMatch.supported_infinitesimal
#print axioms ZilberPink.CurveMatch.supported_infinitesimal
#check ZilberPink.CurveMatch.transfer_obstruction
#print axioms ZilberPink.CurveMatch.transfer_obstruction
#check ZilberPink.CurveMatch.thin_supported
#print axioms ZilberPink.CurveMatch.thin_supported
#check ZilberPink.CurveMatch.exists_transfer_polynomial
#print axioms ZilberPink.CurveMatch.exists_transfer_polynomial
#check ZilberPink.CurveMatch.exists_polynomial
#print axioms ZilberPink.CurveMatch.exists_polynomial
#check ZilberPink.Coordinates.Variation.LocalHodgeRepresentation.gain_difference_le
#print axioms ZilberPink.Coordinates.Variation.LocalHodgeRepresentation.gain_difference_le
#check ZilberPink.Coordinates.Variation.LocalHodgeRepresentation.optima_eq_of_relative_one
#print axioms ZilberPink.Coordinates.Variation.LocalHodgeRepresentation.optima_eq_of_relative_one
#check ZilberPink.Coordinates.Variation.LocalHodgeRepresentation.residual_subset_relativeSupport
#print axioms ZilberPink.Coordinates.Variation.LocalHodgeRepresentation.residual_subset_relativeSupport
#check ZilberPink.Coordinates.Variation.LocalHodgeRepresentation.exceptional_empty_of_envelope_one
#print axioms ZilberPink.Coordinates.Variation.LocalHodgeRepresentation.exceptional_empty_of_envelope_one
#check ZilberPink.Coordinates.Variation.LocalHodgeRepresentation.residual_extension_bound
#print axioms ZilberPink.Coordinates.Variation.LocalHodgeRepresentation.residual_extension_bound
#check ZilberPink.Coordinates.Variation.LocalHodgeRepresentation.optimum_extension_bound
#print axioms ZilberPink.Coordinates.Variation.LocalHodgeRepresentation.optimum_extension_bound
#check ZilberPink.Coordinates.Variation.LocalHodgeRepresentation.optimum_period_bound
#print axioms ZilberPink.Coordinates.Variation.LocalHodgeRepresentation.optimum_period_bound
#check ZilberPink.Coordinates.Variation.LocalHodgeRepresentation.optimum_point_full_period
#print axioms ZilberPink.Coordinates.Variation.LocalHodgeRepresentation.optimum_point_full_period
#check ZilberPink.Coordinates.PairProjector.bound_pointEnvelope_off_support
#print axioms ZilberPink.Coordinates.PairProjector.bound_pointEnvelope_off_support
#check ZilberPink.Coordinates.PairProjector.bound_off_support
#print axioms ZilberPink.Coordinates.PairProjector.bound_off_support
#check ZilberPink.Coordinates.PairProjector.bound_of_relative_loss
#print axioms ZilberPink.Coordinates.PairProjector.bound_of_relative_loss
#check ZilberPink.Coordinates.PairProjector.bound_of_represented_one
#print axioms ZilberPink.Coordinates.PairProjector.bound_of_represented_one
#check ZilberPink.Coordinates.PairProjector.bound_of_source_gap
#print axioms ZilberPink.Coordinates.PairProjector.bound_of_source_gap
#check ZilberPink.Coordinates.PairProjector.bound_of_elliptic_period_gap
#print axioms ZilberPink.Coordinates.PairProjector.bound_of_elliptic_period_gap
#check ZilberPink.Coordinates.PairProjector.residual_empty_ternary
#print axioms ZilberPink.Coordinates.PairProjector.residual_empty_ternary
#check ZilberPink.Coordinates.PairProjector.residual_bound_ternary
#print axioms ZilberPink.Coordinates.PairProjector.residual_bound_ternary
#check ZilberPink.Coordinates.PairProjector.optima_eq_ternary
#print axioms ZilberPink.Coordinates.PairProjector.optima_eq_ternary
#check ZilberPink.Coordinates.PairProjector.bound_split_ternary_one
#print axioms ZilberPink.Coordinates.PairProjector.bound_split_ternary_one
#check ZilberPink.Coordinates.Variation.dual_properGraph
#print axioms ZilberPink.Coordinates.Variation.dual_properGraph
#check ZilberPink.Coordinates.DualLie.ProperGraph.exists_intertwiner
#print axioms ZilberPink.Coordinates.DualLie.ProperGraph.exists_intertwiner
#check ZilberPink.Coordinates.Variation.dual_comparison
#print axioms ZilberPink.Coordinates.Variation.dual_comparison
#check ZilberPink.Coordinates.Variation.dual_line_mem
#print axioms ZilberPink.Coordinates.Variation.dual_line_mem
#check ZilberPink.Coordinates.DualLie.finite_dominating_zeros
#print axioms ZilberPink.Coordinates.DualLie.finite_dominating_zeros
#check ZilberPink.Coordinates.Variation.dual_finite
#print axioms ZilberPink.Coordinates.Variation.dual_finite
#check ZilberPink.Coordinates.Variation.dual_finite_full
#print axioms ZilberPink.Coordinates.Variation.dual_finite_full
#check ZilberPink.Coordinates.CoupledLie.exists_comparison
#print axioms ZilberPink.Coordinates.CoupledLie.exists_comparison
#check ZilberPink.Coordinates.Variation.coupled_loss
#print axioms ZilberPink.Coordinates.Variation.coupled_loss
#check ZilberPink.Coordinates.CoupledLie.Adjoint.rank_le_projected
#print axioms ZilberPink.Coordinates.CoupledLie.Adjoint.rank_le_projected
#check ZilberPink.Coordinates.Variation.coupled_comparison
#print axioms ZilberPink.Coordinates.Variation.coupled_comparison
#check ZilberPink.Coordinates.Variation.coupled_line
#print axioms ZilberPink.Coordinates.Variation.coupled_line
#check ZilberPink.Coordinates.Variation.coupled_polynomial
#print axioms ZilberPink.Coordinates.Variation.coupled_polynomial
#check ZilberPink.Coordinates.Variation.coupled_finite
#print axioms ZilberPink.Coordinates.Variation.coupled_finite
#check ZilberPink.Coordinates.Variation.coupled_finite_defect
#print axioms ZilberPink.Coordinates.Variation.coupled_finite_defect
#check ZilberPink.Fuchsian.Realization.frequently_regularVelocity
#print axioms ZilberPink.Fuchsian.Realization.frequently_regularVelocity
#check ZilberPink.Coordinates.Variation.domain_le_monodromy_sup_point
#print axioms ZilberPink.Coordinates.Variation.domain_le_monodromy_sup_point
#check ZilberPink.Coordinates.LineProduct.retained_finite_of_large
#print axioms ZilberPink.Coordinates.LineProduct.retained_finite_of_large
#check ZilberPink.Coordinates.LineProduct.retained_power_optima
#print axioms ZilberPink.Coordinates.LineProduct.retained_power_optima
#check ZilberPink.Coordinates.LineProduct.retained_mixed_optima
#print axioms ZilberPink.Coordinates.LineProduct.retained_mixed_optima
#check ZilberPink.Coordinates.LineProduct.FinitePairs.special_finite
#print axioms ZilberPink.Coordinates.LineProduct.FinitePairs.special_finite
#check ZilberPink.Coordinates.LineProduct.loss_eq_pair
#print axioms ZilberPink.Coordinates.LineProduct.loss_eq_pair
#check ZilberPink.Coordinates.LineProduct.doubleDrops_finite
#print axioms ZilberPink.Coordinates.LineProduct.doubleDrops_finite
#check ZilberPink.Coordinates.LineProduct.divisors_finite
#print axioms ZilberPink.Coordinates.LineProduct.divisors_finite
#check ZilberPink.Coordinates.LineProduct.mixed_divisors_finite
#print axioms ZilberPink.Coordinates.LineProduct.mixed_divisors_finite
#check ZilberPink.Coordinates.LineProduct.power_divisors_finite
#print axioms ZilberPink.Coordinates.LineProduct.power_divisors_finite
#check ZilberPink.Coordinates.LineProduct.represented_period_divisors
#print axioms ZilberPink.Coordinates.LineProduct.represented_period_divisors
#check ZilberPink.Coordinates.LineProduct.retained_optima_of_two
#print axioms ZilberPink.Coordinates.LineProduct.retained_optima_of_two
#check ZilberPink.Coordinates.LineProduct.ExceptPair.retained_optima
#print axioms ZilberPink.Coordinates.LineProduct.ExceptPair.retained_optima
#check ZilberPink.Coordinates.LineProduct.ExceptPair.retained_defects
#print axioms ZilberPink.Coordinates.LineProduct.ExceptPair.retained_defects
#check ZilberPink.Coordinates.Variation.pullback_monodromy_lie_of_same_image
#print axioms ZilberPink.Coordinates.Variation.pullback_monodromy_lie_of_same_image
#check ZilberPink.Coordinates.Variation.product_ideal_eq
#print axioms ZilberPink.Coordinates.Variation.product_ideal_eq
#check ZilberPink.Coordinates.WeightedVariation.domain_envelope_of_images
#print axioms ZilberPink.Coordinates.WeightedVariation.domain_envelope_of_images
#check ZilberPink.Coordinates.WeightedVariation.defined_of_images
#print axioms ZilberPink.Coordinates.WeightedVariation.defined_of_images
#check ZilberPink.Coordinates.Variation.product_special_defined
#print axioms ZilberPink.Coordinates.Variation.product_special_defined
#check ZilberPink.Coordinates.Variation.dual_defined
#print axioms ZilberPink.Coordinates.Variation.dual_defined
#check ZilberPink.Coordinates.LineProduct.optimum_defined
#print axioms ZilberPink.Coordinates.LineProduct.optimum_defined
#check ZilberPink.Fuchsian.Realization.le_one_of_supported_symmetry
#print axioms ZilberPink.Fuchsian.Realization.le_one_of_supported_symmetry
#check ZilberPink.Fuchsian.Realization.eventually_supported_nonstationary
#print axioms ZilberPink.Fuchsian.Realization.eventually_supported_nonstationary
#check ZilberPink.Fuchsian.Realization.normalizes_projectedSymmetries
#print axioms ZilberPink.Fuchsian.Realization.normalizes_projectedSymmetries
#check ZilberPink.Fuchsian.CurveSymmetry.supportRank_le
#print axioms ZilberPink.Fuchsian.CurveSymmetry.supportRank_le
#check ZilberPink.Fuchsian.CurveSymmetry.supportRank_transport
#print axioms ZilberPink.Fuchsian.CurveSymmetry.supportRank_transport
#check ZilberPink.Fuchsian.Realization.eventually_le_one_of_supported_symmetry
#print axioms ZilberPink.Fuchsian.Realization.eventually_le_one_of_supported_symmetry
#check ZilberPink.Fuchsian.Realization.symmetry_parabolic_of_full
#print axioms ZilberPink.Fuchsian.Realization.symmetry_parabolic_of_full
#check ZilberPink.Fuchsian.Realization.finite_parabolic_of_pos
#print axioms ZilberPink.Fuchsian.Realization.finite_parabolic_of_pos
#check ZilberPink.Fuchsian.Realization.normalizes_symmetries
#print axioms ZilberPink.Fuchsian.Realization.normalizes_symmetries
#check ZilberPink.Fuchsian.Realization.symmetry_of_bracket
#print axioms ZilberPink.Fuchsian.Realization.symmetry_of_bracket
#check ZilberPink.Coordinates.filtered_rank_le_of_normalizes_grading
#print axioms ZilberPink.Coordinates.filtered_rank_le_of_normalizes_grading
#check ZilberPink.Coordinates.Variation.curveLosses_eq
#print axioms ZilberPink.Coordinates.Variation.curveLosses_eq
#check ZilberPink.Coordinates.Variation.countable_points_off_curveLosses
#print axioms ZilberPink.Coordinates.Variation.countable_points_off_curveLosses
#check ZilberPink.Coordinates.Variation.exists_genericSlices
#print axioms ZilberPink.Coordinates.Variation.exists_genericSlices
#check ZilberPink.Coordinates.Variation.GenericSlices.vertical_eq
#print axioms ZilberPink.Coordinates.Variation.GenericSlices.vertical_eq
#check ZilberPink.Coordinates.Variation.GenericSlices.horizontal_eq
#print axioms ZilberPink.Coordinates.Variation.GenericSlices.horizontal_eq
#check ZilberPink.Coordinates.Variation.FullSlices.intersections_finite
#print axioms ZilberPink.Coordinates.Variation.FullSlices.intersections_finite
#check ZilberPink.Coordinates.Variation.curveLosses_finite_iff
#print axioms ZilberPink.Coordinates.Variation.curveLosses_finite_iff
#check ZilberPink.Coordinates.Variation.product_curves_finite_iff
#print axioms ZilberPink.Coordinates.Variation.product_curves_finite_iff
#check ZilberPink.Coordinates.Variation.product_curves_finite_iff_generic
#print axioms ZilberPink.Coordinates.Variation.product_curves_finite_iff_generic
#check ZilberPink.Coordinates.Variation.MonodromySplit.orbitRank_at
#print axioms ZilberPink.Coordinates.Variation.MonodromySplit.orbitRank_at
#check ZilberPink.Coordinates.Variation.MonodromySplit.orbitFromMonodromy_iff
#print axioms ZilberPink.Coordinates.Variation.MonodromySplit.orbitFromMonodromy_iff
#check ZilberPink.Coordinates.Variation.directSum_additive_of_orbitFromMonodromy
#print axioms ZilberPink.Coordinates.Variation.directSum_additive_of_orbitFromMonodromy
#check ZilberPink.Coordinates.Variation.vertical_rank_of_monodromy
#print axioms ZilberPink.Coordinates.Variation.vertical_rank_of_monodromy
#check ZilberPink.Coordinates.Variation.horizontal_rank_of_monodromy
#print axioms ZilberPink.Coordinates.Variation.horizontal_rank_of_monodromy
#check ZilberPink.Coordinates.Variation.product_curves_finite_iff_factors
#print axioms ZilberPink.Coordinates.Variation.product_curves_finite_iff_factors
#check ZilberPink.Coordinates.Variation.product_curves_finite_requires_factors
#print axioms ZilberPink.Coordinates.Variation.product_curves_finite_requires_factors
#print ZilberPink.Coordinates.Variation.AnchorGraph
#print ZilberPink.Coordinates.Variation.envelopeGain
#print ZilberPink.Coordinates.Variation.envelopeGainSpecials
#print ZilberPink.Coordinates.Variation.envelopeGainLocus
#print ZilberPink.Coordinates.Variation.ProperMonodromyIdealIn
#print ZilberPink.Coordinates.Variation.ProperNormalMonodromyIn
#print ZilberPink.Coordinates.Variation.connectedMonodromy
#print ZilberPink.Coordinates.Variation.anchoredMaxima
#print ZilberPink.Coordinates.Variation.residualDrops
#print ZilberPink.Coordinates.PairProjector.fromArithmetic
#print ZilberPink.Coordinates.PairProjector.ResidualDropEstimate
#print ZilberPink.Coordinates.IrreducibleFactors.AnchoredMaximaTest
#print ZilberPink.Coordinates.OwnEnvelope.powerEnvelope
#print ZilberPink.Coordinates.OwnEnvelope.arithmeticPowerOptima
#print ZilberPink.Coordinates.OwnEnvelope.conjugatesThrough
#print ZilberPink.Coordinates.RelativeExcess.points
#print ZilberPink.Coordinates.RelativeExcess.tuple
#print ZilberPink.Coordinates.RelativeExcess.value
#print ZilberPink.Coordinates.RelativeExcess.gain
#print ZilberPink.Coordinates.RelativeExcess.dimension
#print ZilberPink.Coordinates.RelativeExcess.Increases
#print ZilberPink.Coordinates.RelativeExcess.GrowthTest
#print ZilberPink.Coordinates.RelativeExcess.RationalGrowth
#print ZilberPink.Coordinates.RelativeExcess.OneArity
#print ZilberPink.Coordinates.RelativeExcess.RationalOneArity
#check ZilberPink.Coordinates.Variation.exists_generic_piece_mark
#print axioms ZilberPink.Coordinates.Variation.exists_generic_piece_mark
#check ZilberPink.Coordinates.Variation.finiteOrbit_gradingVector
#print axioms ZilberPink.Coordinates.Variation.finiteOrbit_gradingVector
#check ZilberPink.Coordinates.Variation.frequently_same_restriction
#print axioms ZilberPink.Coordinates.Variation.frequently_same_restriction
#check ZilberPink.Coordinates.Variation.exists_anchor_isometry
#print axioms ZilberPink.Coordinates.Variation.exists_anchor_isometry
#check ZilberPink.Coordinates.Variation.near_conjugate_joint
#print axioms ZilberPink.Coordinates.Variation.near_conjugate_joint
#check ZilberPink.Coordinates.Variation.near_joint_graph
#print axioms ZilberPink.Coordinates.Variation.near_joint_graph
#check ZilberPink.Coordinates.Variation.anchor_kernel
#print axioms ZilberPink.Coordinates.Variation.anchor_kernel
#check ZilberPink.Coordinates.Variation.exists_chartLie_le_conjugate
#print axioms ZilberPink.Coordinates.Variation.exists_chartLie_le_conjugate
#check ZilberPink.Coordinates.Variation.increment_le_of_near_kernel
#print axioms ZilberPink.Coordinates.Variation.increment_le_of_near_kernel
#check ZilberPink.Coordinates.Variation.point_gain_le_of_graph
#print axioms ZilberPink.Coordinates.Variation.point_gain_le_of_graph
#check ZilberPink.Coordinates.Variation.envelopeGain_le_point
#print axioms ZilberPink.Coordinates.Variation.envelopeGain_le_point
#check ZilberPink.Coordinates.Variation.envelopeGain_minimum
#print axioms ZilberPink.Coordinates.Variation.envelopeGain_minimum
#check ZilberPink.Coordinates.Variation.envelopeGain_antitone
#print axioms ZilberPink.Coordinates.Variation.envelopeGain_antitone
#check ZilberPink.Coordinates.Variation.envelope_contraction
#print axioms ZilberPink.Coordinates.Variation.envelope_contraction
#check ZilberPink.Coordinates.Variation.exists_defect_noncontraction
#print axioms ZilberPink.Coordinates.Variation.exists_defect_noncontraction
#check ZilberPink.Coordinates.Variation.envelopeGain_very_general
#print axioms ZilberPink.Coordinates.Variation.envelopeGain_very_general
#check ZilberPink.Coordinates.Variation.envelopeGainLocus_eq_iUnion
#print axioms ZilberPink.Coordinates.Variation.envelopeGainLocus_eq_iUnion
#check ZilberPink.Coordinates.Variation.countable_envelopeGainSpecials
#print axioms ZilberPink.Coordinates.Variation.countable_envelopeGainSpecials
#check ZilberPink.Coordinates.Variation.domain_envelope_iff_point
#print axioms ZilberPink.Coordinates.Variation.domain_envelope_iff_point
#check ZilberPink.Coordinates.Variation.pathSpecial_defined_iff_algebraicPoint
#print axioms ZilberPink.Coordinates.Variation.pathSpecial_defined_iff_algebraicPoint
#check ZilberPink.Coordinates.Variation.pathSpecial_defined_iff_point
#print axioms ZilberPink.Coordinates.Variation.pathSpecial_defined_iff_point
#check ZilberPink.Coordinates.Variation.domain_envelope_iff_all_specials_defined
#print axioms ZilberPink.Coordinates.Variation.domain_envelope_iff_all_specials_defined
#check ZilberPink.Coordinates.Variation.domain_envelope_iff_exists_defined_special
#print axioms ZilberPink.Coordinates.Variation.domain_envelope_iff_exists_defined_special
#check ZilberPink.Coordinates.Variation.arithmetic_optima_eq
#print axioms ZilberPink.Coordinates.Variation.arithmetic_optima_eq
#check ZilberPink.Coordinates.Variation.optimum_defined_iff_contains_neutral
#print axioms ZilberPink.Coordinates.Variation.optimum_defined_iff_contains_neutral
#check ZilberPink.Coordinates.Variation.optimum_point_gain
#print axioms ZilberPink.Coordinates.Variation.optimum_point_gain
#check ZilberPink.Coordinates.Variation.optimum_all_projector_failure
#print axioms ZilberPink.Coordinates.Variation.optimum_all_projector_failure
#check ZilberPink.Coordinates.Variation.optimum_defined_of_lift
#print axioms ZilberPink.Coordinates.Variation.optimum_defined_of_lift
#check ZilberPink.Coordinates.Variation.envelopeGain_pullback
#print axioms ZilberPink.Coordinates.Variation.envelopeGain_pullback
#check ZilberPink.Coordinates.Variation.envelopeGain_le_source
#print axioms ZilberPink.Coordinates.Variation.envelopeGain_le_source
#check ZilberPink.Coordinates.Variation.residual_gain
#print axioms ZilberPink.Coordinates.Variation.residual_gain
#check ZilberPink.Coordinates.Variation.residual_not_lift
#print axioms ZilberPink.Coordinates.Variation.residual_not_lift
#check ZilberPink.Coordinates.Variation.domain_envelope_le_normalizer
#print axioms ZilberPink.Coordinates.Variation.domain_envelope_le_normalizer
#check ZilberPink.Coordinates.Variation.pathSpecial_defined_of_fullMonodromyLie
#print axioms ZilberPink.Coordinates.Variation.pathSpecial_defined_of_fullMonodromyLie
#check ZilberPink.Coordinates.Variation.domain_eq_monodromy_add_centralizer
#print axioms ZilberPink.Coordinates.Variation.domain_eq_monodromy_add_centralizer
#check ZilberPink.Coordinates.Variation.envelopeGain_le_centralizer_increment
#print axioms ZilberPink.Coordinates.Variation.envelopeGain_le_centralizer_increment
#check ZilberPink.Coordinates.Variation.domain_envelope_of_scalar_centralizer
#print axioms ZilberPink.Coordinates.Variation.domain_envelope_of_scalar_centralizer
#check ZilberPink.Coordinates.Variation.domain_envelope_of_irreducible_monodromyLie
#print axioms ZilberPink.Coordinates.Variation.domain_envelope_of_irreducible_monodromyLie
#check ZilberPink.Coordinates.Variation.exists_finiteOrbit_envelope_directions
#print axioms ZilberPink.Coordinates.Variation.exists_finiteOrbit_envelope_directions
#check ZilberPink.Coordinates.Variation.pointOrbitRank_eq_iff_monodromy_le
#print axioms ZilberPink.Coordinates.Variation.pointOrbitRank_eq_iff_monodromy_le
#check ZilberPink.Coordinates.Variation.genericGroup_eq_of_full_orbit
#print axioms ZilberPink.Coordinates.Variation.genericGroup_eq_of_full_orbit
#check ZilberPink.Coordinates.Variation.properMonodromyIdealIn_envelope
#print axioms ZilberPink.Coordinates.Variation.properMonodromyIdealIn_envelope
#check ZilberPink.Coordinates.Variation.properNormalMonodromyIn_envelope
#print axioms ZilberPink.Coordinates.Variation.properNormalMonodromyIn_envelope
#check ZilberPink.Coordinates.Variation.pathSpecial_defined_of_no_properNormalMonodromyIn
#print axioms ZilberPink.Coordinates.Variation.pathSpecial_defined_of_no_properNormalMonodromyIn
#check ZilberPink.Coordinates.Variation.maximal_pathSpecial_defined_of_simple
#print axioms ZilberPink.Coordinates.Variation.maximal_pathSpecial_defined_of_simple
#check ZilberPink.Coordinates.Variation.MonodromySplit.maximal_pathSpecial_defined_of_simple_rat
#print axioms ZilberPink.Coordinates.Variation.MonodromySplit.maximal_pathSpecial_defined_of_simple_rat
#check ZilberPink.Coordinates.Variation.pathSpecial_defined_of_simple_envelope
#print axioms ZilberPink.Coordinates.Variation.pathSpecial_defined_of_simple_envelope
#check ZilberPink.Coordinates.RationalGroup.component_normal_of_ideal
#print axioms ZilberPink.Coordinates.RationalGroup.component_normal_of_ideal
#check ZilberPink.Coordinates.RationalGroup.frameClosure_component
#print axioms ZilberPink.Coordinates.RationalGroup.frameClosure_component
#check ZilberPink.Coordinates.RationalGroup.frameClosure_diff_component
#print axioms ZilberPink.Coordinates.RationalGroup.frameClosure_diff_component
#check ZilberPink.Coordinates.CMSweep.arithmeticCompetitors_iff_complex
#print axioms ZilberPink.Coordinates.CMSweep.arithmeticCompetitors_iff_complex
#check ZilberPink.Coordinates.RationalSweep.arithmeticTest_iff_complex
#print axioms ZilberPink.Coordinates.RationalSweep.arithmeticTest_iff_complex
#check ZilberPink.Coordinates.IrreducibleFactors.estimate_iff_anchoredMaxima
#print axioms ZilberPink.Coordinates.IrreducibleFactors.estimate_iff_anchoredMaxima
#check ZilberPink.Coordinates.PairProjector.exists_finite_fromArithmetic
#print axioms ZilberPink.Coordinates.PairProjector.exists_finite_fromArithmetic
#check ZilberPink.Coordinates.PairProjector.bound_fromArithmetic
#print axioms ZilberPink.Coordinates.PairProjector.bound_fromArithmetic
#check ZilberPink.Coordinates.PairProjector.residual_eq_diff
#print axioms ZilberPink.Coordinates.PairProjector.residual_eq_diff
#check ZilberPink.Coordinates.PairProjector.bound_iff_residual
#print axioms ZilberPink.Coordinates.PairProjector.bound_iff_residual
#check ZilberPink.Coordinates.PairProjector.rational_iff_residual_drops
#print axioms ZilberPink.Coordinates.PairProjector.rational_iff_residual_drops
#check ZilberPink.Coordinates.OwnEnvelope.power_eq
#print axioms ZilberPink.Coordinates.OwnEnvelope.power_eq
#check ZilberPink.Coordinates.OwnEnvelope.domain_envelope_power_succ
#print axioms ZilberPink.Coordinates.OwnEnvelope.domain_envelope_power_succ
#check ZilberPink.Coordinates.OwnEnvelope.optimum_slice_powerEnvelope
#print axioms ZilberPink.Coordinates.OwnEnvelope.optimum_slice_powerEnvelope
#check ZilberPink.Coordinates.OwnEnvelope.optimum_sdim_powerEnvelope
#print axioms ZilberPink.Coordinates.OwnEnvelope.optimum_sdim_powerEnvelope
#check ZilberPink.Coordinates.OwnEnvelope.optimum_defect_powerEnvelope
#print axioms ZilberPink.Coordinates.OwnEnvelope.optimum_defect_powerEnvelope
#check ZilberPink.Coordinates.OwnEnvelope.optimum_dimension_gain_antitone
#print axioms ZilberPink.Coordinates.OwnEnvelope.optimum_dimension_gain_antitone
#check ZilberPink.Coordinates.OwnEnvelope.uniform_conjugatesThrough
#print axioms ZilberPink.Coordinates.OwnEnvelope.uniform_conjugatesThrough
#check ZilberPink.Coordinates.OwnEnvelope.finite_relations_of_arithmetic_power
#print axioms ZilberPink.Coordinates.OwnEnvelope.finite_relations_of_arithmetic_power
#check ZilberPink.Coordinates.OwnEnvelope.uniform_conjugates_of_arithmetic_power
#print axioms ZilberPink.Coordinates.OwnEnvelope.uniform_conjugates_of_arithmetic_power
#check ZilberPink.Coordinates.OwnEnvelope.uniform_optima_of_arithmetic_power
#print axioms ZilberPink.Coordinates.OwnEnvelope.uniform_optima_of_arithmetic_power
#check ZilberPink.Coordinates.RelativeExcess.fiber_bound
#print axioms ZilberPink.Coordinates.RelativeExcess.fiber_bound
#check ZilberPink.Coordinates.RelativeExcess.lower_bound
#print axioms ZilberPink.Coordinates.RelativeExcess.lower_bound
#check ZilberPink.Coordinates.RelativeExcess.minimum
#print axioms ZilberPink.Coordinates.RelativeExcess.minimum
#check ZilberPink.Coordinates.RelativeExcess.finite_minimum
#print axioms ZilberPink.Coordinates.RelativeExcess.finite_minimum
#check ZilberPink.Coordinates.RelativeExcess.fiber_optimum_of_optimum
#print axioms ZilberPink.Coordinates.RelativeExcess.fiber_optimum_of_optimum
#check ZilberPink.Coordinates.RelativeExcess.append_lower
#print axioms ZilberPink.Coordinates.RelativeExcess.append_lower
#check ZilberPink.Coordinates.RelativeExcess.finite_append
#print axioms ZilberPink.Coordinates.RelativeExcess.finite_append
#check ZilberPink.Coordinates.RelativeExcess.optimal_tuple
#print axioms ZilberPink.Coordinates.RelativeExcess.optimal_tuple
#check ZilberPink.Coordinates.RelativeExcess.value_zero_iff
#print axioms ZilberPink.Coordinates.RelativeExcess.value_zero_iff
#check ZilberPink.Coordinates.RelativeExcess.value_le_cons
#print axioms ZilberPink.Coordinates.RelativeExcess.value_le_cons
#check ZilberPink.Coordinates.RelativeExcess.finite_no_increase
#print axioms ZilberPink.Coordinates.RelativeExcess.finite_no_increase
#check ZilberPink.Coordinates.RelativeExcess.exists_list
#print axioms ZilberPink.Coordinates.RelativeExcess.exists_list
#check ZilberPink.Coordinates.RelativeExcess.increases_sublist
#print axioms ZilberPink.Coordinates.RelativeExcess.increases_sublist
#check ZilberPink.Coordinates.RelativeExcess.length_le_value
#print axioms ZilberPink.Coordinates.RelativeExcess.length_le_value
#check ZilberPink.Coordinates.RelativeExcess.gain_dimension_mono
#print axioms ZilberPink.Coordinates.RelativeExcess.gain_dimension_mono
#check ZilberPink.Coordinates.RelativeExcess.value_eq_of_entries
#print axioms ZilberPink.Coordinates.RelativeExcess.value_eq_of_entries
#check ZilberPink.Coordinates.RelativeExcess.finite_iff_saturated
#print axioms ZilberPink.Coordinates.RelativeExcess.finite_iff_saturated
#check ZilberPink.Coordinates.RelativeExcess.finite_iff_bounded_gain
#print axioms ZilberPink.Coordinates.RelativeExcess.finite_iff_bounded_gain
#check ZilberPink.Coordinates.RelativeExcess.finite_iff_growth
#print axioms ZilberPink.Coordinates.RelativeExcess.finite_iff_growth
#check ZilberPink.Coordinates.RelativeExcess.finite_iff_oneArity
#print axioms ZilberPink.Coordinates.RelativeExcess.finite_iff_oneArity
#check ZilberPink.Coordinates.RelativeExcess.rational_iff_growth
#print axioms ZilberPink.Coordinates.RelativeExcess.rational_iff_growth
#check ZilberPink.Coordinates.RelativeExcess.rational_iff_oneArity
#print axioms ZilberPink.Coordinates.RelativeExcess.rational_iff_oneArity
#check ZilberPink.Coordinates.BKU.iff_residual_drops_of_traces
#print axioms ZilberPink.Coordinates.BKU.iff_residual_drops_of_traces
#check ZilberPink.Coordinates.BKU.iff_residual_drops_of_realizations
#print axioms ZilberPink.Coordinates.BKU.iff_residual_drops_of_realizations
#check ZilberPink.Coordinates.BKU.iff_growth_of_traces
#print axioms ZilberPink.Coordinates.BKU.iff_growth_of_traces
#check ZilberPink.Coordinates.BKU.iff_growth_of_realizations
#print axioms ZilberPink.Coordinates.BKU.iff_growth_of_realizations
#check ZilberPink.Coordinates.BKU.iff_oneArity_of_traces
#print axioms ZilberPink.Coordinates.BKU.iff_oneArity_of_traces
#check ZilberPink.Coordinates.BKU.iff_oneArity_of_realizations
#print axioms ZilberPink.Coordinates.BKU.iff_oneArity_of_realizations
#print ZilberPink.Coordinates.ProjectiveModel.FieldProjection
#print ZilberPink.Coordinates.CovariantRow.Frame
#print ZilberPink.Coordinates.CovariantRow.Equation
#print ZilberPink.Coordinates.CovariantRow.Equation.Solution
#print ZilberPink.Coordinates.Variation.gradingVector
#print ZilberPink.Coordinates.Variation.ArithmeticPatch.transported
#print ZilberPink.Coordinates.Variation.ArithmeticPatch.ShortSlots
#print ZilberPink.Coordinates.Variation.ArithmeticPatch.LinearFailure
#print ZilberPink.Coordinates.Variation.ArithmeticPatch.LinearPersistence
#print ZilberPink.Coordinates.Variation.ArithmeticPatch.HasLeibnizLifts
#print ZilberPink.Coordinates.Variation.ArithmeticPatch.FirstOrderMatch
#print ZilberPink.Coordinates.Variation.ArithmeticPatch.AllConjugatesMatch
#print ZilberPink.Coordinates.FieldRelation.Lifts
#print ZilberPink.Coordinates.FieldRelation.Consistent
#print ZilberPink.Coordinates.FieldTransport.Coherent
#print ZilberPink.Coordinates.FieldTransport.FirstOrderReal
#print ZilberPink.Coordinates.FieldTransport.Parallel
#print ZilberPink.Coordinates.FieldProjector.Candidate
#print ZilberPink.Coordinates.FieldProjector.Candidate.rank
#print ZilberPink.Coordinates.FieldProjector.LinearAt
#print ZilberPink.Coordinates.FieldProjector.LiftLinear
#print ZilberPink.Coordinates.BKU.ProjectorConsistency
#print ZilberPink.Coordinates.BKU.ExceptionalDenominators
#check ZilberPink.Coordinates.ProjectiveModel.StableOverAlgebraics.exists_fieldProjection
#print axioms ZilberPink.Coordinates.ProjectiveModel.StableOverAlgebraics.exists_fieldProjection
#check ZilberPink.Coordinates.CovariantRow.Frame.mem_short
#print axioms ZilberPink.Coordinates.CovariantRow.Frame.mem_short
#check ZilberPink.Coordinates.CovariantRow.speed
#print axioms ZilberPink.Coordinates.CovariantRow.speed
#check ZilberPink.Coordinates.CovariantRow.Equation.word_center
#print axioms ZilberPink.Coordinates.CovariantRow.Equation.word_center
#check ZilberPink.Coordinates.CovariantRow.Equation.iterate_pair
#print axioms ZilberPink.Coordinates.CovariantRow.Equation.iterate_pair
#check ZilberPink.Coordinates.CovariantRow.Equation.vanishes_iff_short
#print axioms ZilberPink.Coordinates.CovariantRow.Equation.vanishes_iff_short
#check ZilberPink.Coordinates.CovariantRow.Equation.crossing
#print axioms ZilberPink.Coordinates.CovariantRow.Equation.crossing
#check ZilberPink.Coordinates.Variation.gradingVector_rational
#print axioms ZilberPink.Coordinates.Variation.gradingVector_rational
#check ZilberPink.Coordinates.Variation.gradingVector_piece
#print axioms ZilberPink.Coordinates.Variation.gradingVector_piece
#check ZilberPink.Coordinates.Variation.gradingVector_persists_iff
#print axioms ZilberPink.Coordinates.Variation.gradingVector_persists_iff
#check ZilberPink.Coordinates.Variation.arithmeticSpecials_iff_point_envelope
#print axioms ZilberPink.Coordinates.Variation.arithmeticSpecials_iff_point_envelope
#check ZilberPink.Coordinates.Variation.arithmeticSpecials_iff_short
#print axioms ZilberPink.Coordinates.Variation.arithmeticSpecials_iff_short
#check ZilberPink.Coordinates.Variation.arithmeticSpecials_iff_surjective
#print axioms ZilberPink.Coordinates.Variation.arithmeticSpecials_iff_surjective
#check ZilberPink.Coordinates.Variation.point_envelope_pullback
#print axioms ZilberPink.Coordinates.Variation.point_envelope_pullback
#check ZilberPink.Coordinates.Variation.rank_eq_of_represented
#print axioms ZilberPink.Coordinates.Variation.rank_eq_of_represented
#check ZilberPink.Coordinates.Variation.optimum_envelope_gap
#print axioms ZilberPink.Coordinates.Variation.optimum_envelope_gap
#check ZilberPink.Coordinates.Variation.exists_optimum_projector_failure
#print axioms ZilberPink.Coordinates.Variation.exists_optimum_projector_failure
#check ZilberPink.Coordinates.PairDrop.arithmetic_iff_point_envelope
#print axioms ZilberPink.Coordinates.PairDrop.arithmetic_iff_point_envelope
#check ZilberPink.Coordinates.Variation.ArithmeticPatch.shortSlots_iff
#print axioms ZilberPink.Coordinates.Variation.ArithmeticPatch.shortSlots_iff
#check ZilberPink.Coordinates.Variation.ArithmeticPatch.short_projector_iff
#print axioms ZilberPink.Coordinates.Variation.ArithmeticPatch.short_projector_iff
#check ZilberPink.Coordinates.Variation.ArithmeticPatch.projector_crossing
#print axioms ZilberPink.Coordinates.Variation.ArithmeticPatch.projector_crossing
#check ZilberPink.Coordinates.Variation.ArithmeticPatch.projector_linearFailure
#print axioms ZilberPink.Coordinates.Variation.ArithmeticPatch.projector_linearFailure
#check ZilberPink.Coordinates.Variation.ArithmeticPatch.rank_eq_of_linear
#print axioms ZilberPink.Coordinates.Variation.ArithmeticPatch.rank_eq_of_linear
#check ZilberPink.Coordinates.Variation.ArithmeticPatch.LinearFailure.integer
#print axioms ZilberPink.Coordinates.Variation.ArithmeticPatch.LinearFailure.integer
#check ZilberPink.Coordinates.Variation.ArithmeticPatch.LinearFailure.non_tangent
#print axioms ZilberPink.Coordinates.Variation.ArithmeticPatch.LinearFailure.non_tangent
#check ZilberPink.Coordinates.Variation.ArithmeticPatch.LinearFailure.frequently_separated
#print axioms ZilberPink.Coordinates.Variation.ArithmeticPatch.LinearFailure.frequently_separated
#check ZilberPink.Coordinates.Variation.ArithmeticPatch.linearPersistence_iff
#print axioms ZilberPink.Coordinates.Variation.ArithmeticPatch.linearPersistence_iff
#check ZilberPink.Coordinates.Variation.ArithmeticPatch.leibnizLifts_iff_consistent
#print axioms ZilberPink.Coordinates.Variation.ArithmeticPatch.leibnizLifts_iff_consistent
#check ZilberPink.Coordinates.Variation.ArithmeticPatch.leibnizLift_of_not_linearFailure
#print axioms ZilberPink.Coordinates.Variation.ArithmeticPatch.leibnizLift_of_not_linearFailure
#check ZilberPink.Coordinates.Variation.ArithmeticPatch.leibnizLifts_iff_not_linearFailure
#print axioms ZilberPink.Coordinates.Variation.ArithmeticPatch.leibnizLifts_iff_not_linearFailure
#check ZilberPink.Coordinates.Variation.ArithmeticPatch.rank_eq_of_leibnizLifts
#print axioms ZilberPink.Coordinates.Variation.ArithmeticPatch.rank_eq_of_leibnizLifts
#check ZilberPink.Coordinates.Variation.ArithmeticPatch.FirstOrderMatch.not_failure
#print axioms ZilberPink.Coordinates.Variation.ArithmeticPatch.FirstOrderMatch.not_failure
#check ZilberPink.Coordinates.Variation.ArithmeticPatch.FirstOrderReal.not_failure
#print axioms ZilberPink.Coordinates.Variation.ArithmeticPatch.FirstOrderReal.not_failure
#check ZilberPink.Coordinates.Variation.ArithmeticPatch.FirstOrderReal.exactMatch
#print axioms ZilberPink.Coordinates.Variation.ArithmeticPatch.FirstOrderReal.exactMatch
#check ZilberPink.Coordinates.Variation.ArithmeticPatch.FirstOrderReal.firstOrderMatch
#print axioms ZilberPink.Coordinates.Variation.ArithmeticPatch.FirstOrderReal.firstOrderMatch
#check ZilberPink.Coordinates.Variation.ArithmeticPatch.AllConjugatesMatch.firstOrderReal
#print axioms ZilberPink.Coordinates.Variation.ArithmeticPatch.AllConjugatesMatch.firstOrderReal
#check ZilberPink.Coordinates.Variation.ArithmeticPatch.allConjugatesMatch_iff_regular
#print axioms ZilberPink.Coordinates.Variation.ArithmeticPatch.allConjugatesMatch_iff_regular
#check ZilberPink.Coordinates.Variation.ArithmeticPatch.firstOrderMatch_of_algebraic
#print axioms ZilberPink.Coordinates.Variation.ArithmeticPatch.firstOrderMatch_of_algebraic
#check ZilberPink.Coordinates.Variation.ArithmeticPatch.firstOrderReal_iff_of_algebraic
#print axioms ZilberPink.Coordinates.Variation.ArithmeticPatch.firstOrderReal_iff_of_algebraic
#check ZilberPink.Coordinates.Variation.ArithmeticPatch.allConjugatesMatch_iff_of_normalized
#print axioms ZilberPink.Coordinates.Variation.ArithmeticPatch.allConjugatesMatch_iff_of_normalized
#check ZilberPink.Coordinates.FieldRelation.lifts_iff_consistent
#print axioms ZilberPink.Coordinates.FieldRelation.lifts_iff_consistent
#check ZilberPink.Coordinates.FieldRelation.consistent_iff_polynomial
#print axioms ZilberPink.Coordinates.FieldRelation.consistent_iff_polynomial
#check ZilberPink.Coordinates.FieldTransport.FirstOrderReal.algebraic_over_tuple
#print axioms ZilberPink.Coordinates.FieldTransport.FirstOrderReal.algebraic_over_tuple
#check ZilberPink.Coordinates.FieldTransport.firstOrderReal_iff_algebraic_horizontal
#print axioms ZilberPink.Coordinates.FieldTransport.firstOrderReal_iff_algebraic_horizontal
#check ZilberPink.Coordinates.FieldTransport.firstOrderReal_iff_algebraic_column
#print axioms ZilberPink.Coordinates.FieldTransport.firstOrderReal_iff_algebraic_column
#check ZilberPink.Coordinates.FieldTransport.firstOrderReal_iff_parallel
#print axioms ZilberPink.Coordinates.FieldTransport.firstOrderReal_iff_parallel
#check ZilberPink.Coordinates.FieldTransport.Parallel.exactMatch
#print axioms ZilberPink.Coordinates.FieldTransport.Parallel.exactMatch
#check ZilberPink.Specialization.conjugate_append_near
#print axioms ZilberPink.Specialization.conjugate_append_near
#check ZilberPink.Specialization.Chart.frequently_conjugate
#print axioms ZilberPink.Specialization.Chart.frequently_conjugate
#check ZilberPink.Specialization.Chart.exists_append_projection
#print axioms ZilberPink.Specialization.Chart.exists_append_projection
#check ZilberPink.Coordinates.FieldProjector.Candidate.rank_bound
#print axioms ZilberPink.Coordinates.FieldProjector.Candidate.rank_bound
#check ZilberPink.Coordinates.FieldProjector.minimum_short
#print axioms ZilberPink.Coordinates.FieldProjector.minimum_short
#check ZilberPink.Coordinates.FieldProjector.rank_le_of_linear
#print axioms ZilberPink.Coordinates.FieldProjector.rank_le_of_linear
#check ZilberPink.Coordinates.FieldProjector.rank_le_of_match
#print axioms ZilberPink.Coordinates.FieldProjector.rank_le_of_match
#check ZilberPink.Coordinates.FieldProjector.rank_le_of_leibnizLifts
#print axioms ZilberPink.Coordinates.FieldProjector.rank_le_of_leibnizLifts
#check ZilberPink.Coordinates.FieldProjector.Candidate.trace_normalization
#print axioms ZilberPink.Coordinates.FieldProjector.Candidate.trace_normalization
#check ZilberPink.Coordinates.FieldProjector.allConjugatesMatch_iff
#print axioms ZilberPink.Coordinates.FieldProjector.allConjugatesMatch_iff
#check ZilberPink.Coordinates.FieldProjector.firstOrderMatch_iff_of_mem
#print axioms ZilberPink.Coordinates.FieldProjector.firstOrderMatch_iff_of_mem
#check ZilberPink.Coordinates.FieldProjector.linearAt_iff_leibnizLifts
#print axioms ZilberPink.Coordinates.FieldProjector.linearAt_iff_leibnizLifts
#check ZilberPink.Coordinates.FieldProjector.LinearAt.bound
#print axioms ZilberPink.Coordinates.FieldProjector.LinearAt.bound
#check ZilberPink.Coordinates.FieldProjector.LiftLinear.bound
#print axioms ZilberPink.Coordinates.FieldProjector.LiftLinear.bound
#check ZilberPink.Coordinates.BKU.ProjectorConsistency.pointBound
#print axioms ZilberPink.Coordinates.BKU.ProjectorConsistency.pointBound
#check ZilberPink.Coordinates.BKU.ProjectorConsistency.exceptions
#print axioms ZilberPink.Coordinates.BKU.ProjectorConsistency.exceptions
#check ZilberPink.Coordinates.BKU.iff_arithmetic_of_consistency
#print axioms ZilberPink.Coordinates.BKU.iff_arithmetic_of_consistency
#check ZilberPink.Coordinates.BKU.iff_arithmetic_of_realizations_consistency
#print axioms ZilberPink.Coordinates.BKU.iff_arithmetic_of_realizations_consistency
#check ZilberPink.Coordinates.BKU.ExceptionalDenominators.nonDense
#print axioms ZilberPink.Coordinates.BKU.ExceptionalDenominators.nonDense
#check ZilberPink.Coordinates.BKU.rational_iff_exceptions
#print axioms ZilberPink.Coordinates.BKU.rational_iff_exceptions
#check ZilberPink.Coordinates.BKU.iff_arithmetic_exceptions
#print axioms ZilberPink.Coordinates.BKU.iff_arithmetic_exceptions
#check ZilberPink.Coordinates.AffineLine.transported_projector_two
#print axioms ZilberPink.Coordinates.AffineLine.transported_projector_two
#check ZilberPink.Coordinates.AffineLine.allConjugatesMatch_two
#print axioms ZilberPink.Coordinates.AffineLine.allConjugatesMatch_two
#check ZilberPink.Fuchsian.ArithmeticConnection.exists_patch_of_full
#print axioms ZilberPink.Fuchsian.ArithmeticConnection.exists_patch_of_full
#check ZilberPink.Fuchsian.exists_patch_of_rank_le_three
#print axioms ZilberPink.Fuchsian.exists_patch_of_rank_le_three
#check ZilberPink.Fuchsian.exists_patch_sum_of_rank_le_three
#print axioms ZilberPink.Fuchsian.exists_patch_sum_of_rank_le_three
#check ZilberPink.Fuchsian.Realization.near_conjugate_normalizer
#print axioms ZilberPink.Fuchsian.Realization.near_conjugate_normalizer
#check ZilberPink.Fuchsian.ArithmeticConnection.max_iff_allConjugatesMatch
#print axioms ZilberPink.Fuchsian.ArithmeticConnection.max_iff_allConjugatesMatch
#check ZilberPink.Fuchsian.exists_patch_matching_three
#print axioms ZilberPink.Fuchsian.exists_patch_matching_three
#check ZilberPink.Fuchsian.SpinSquare.Permuted.exists_patch_matching_moving
#print axioms ZilberPink.Fuchsian.SpinSquare.Permuted.exists_patch_matching_moving
#check ZilberPink.Fuchsian.SpinSquare.Permuted.exists_patch_matching_full
#print axioms ZilberPink.Fuchsian.SpinSquare.Permuted.exists_patch_matching_full
#check ZilberPink.Fuchsian.SpinSquare.Dimension.TernaryIdeals.matching_of_commensurable
#print axioms ZilberPink.Fuchsian.SpinSquare.Dimension.TernaryIdeals.matching_of_commensurable
#check ZilberPink.Legendre.Reciprocal.fixed_factor_projector_failure
#print axioms ZilberPink.Legendre.Reciprocal.fixed_factor_projector_failure
#print ZilberPink.Coordinates.StablePowerFiniteness
#print ZilberPink.Coordinates.CurveAndHigherPowers
#print ZilberPink.Coordinates.BKU.RelativeComparisons
#print ZilberPink.Coordinates.BKU.RelativeRealizations
#print ZilberPink.Coordinates.BKU.ChosenComparisons
#print ZilberPink.Coordinates.AffinePrincipal.ControlledPaths
#print ZilberPink.Coordinates.AffinePrincipal.ChosenPointBits
#print ZilberPink.Coordinates.AffinePrincipal.ChosenEscapeTest
#print ZilberPink.Coordinates.AffinePrincipal.MarkedBands
#print ZilberPink.Coordinates.AffinePrincipal.RelativeBands
#print ZilberPink.Coordinates.AffinePrincipal.OptimumTest
#print ZilberPink.Coordinates.Tensor.BKUDetector.Band
#print ZilberPink.Coordinates.Tensor.BKUDetector.CompetitorTest
#print ZilberPink.Coordinates.Variation.HasArithmeticCharts
#print ZilberPink.Coordinates.Variation.strictDefectLocus
#print ZilberPink.Coordinates.Variation.RelativeJetPatches
#print ZilberPink.Coordinates.Variation.OptimumJetPatches
#print ZilberPink.Coordinates.Variation.ArithmeticPatch.HasRankJetTest
#print ZilberPink.Coordinates.Variation.OptimumBands
#print ZilberPink.Fuchsian.Infinitesimal.TraceEvidence.NetworkTest
#print ZilberPink.Fuchsian.Infinitesimal.TraceEvidence.GeometricTest
#print ZilberPink.Fuchsian.Infinitesimal.TraceEvidence.Geometric
#print ZilberPink.Fuchsian.Infinitesimal.TraceEvidence.Form
#print ZilberPink.Fuchsian.Infinitesimal.TraceEvidence.Summand
#check ZilberPink.Coordinates.BKU.Conjecture.powers
#print axioms ZilberPink.Coordinates.BKU.Conjecture.powers
#check ZilberPink.Coordinates.BKU.iff_rational_of_realizations
#print axioms ZilberPink.Coordinates.BKU.iff_rational_of_realizations
#check ZilberPink.Coordinates.BKU.selected_powers_iff
#print axioms ZilberPink.Coordinates.BKU.selected_powers_iff
#check ZilberPink.Coordinates.BKU.of_selected_comparisons
#print axioms ZilberPink.Coordinates.BKU.of_selected_comparisons
#check ZilberPink.Coordinates.BKU.of_realizations_and_rational_comparisons
#print axioms ZilberPink.Coordinates.BKU.of_realizations_and_rational_comparisons
#check ZilberPink.Coordinates.BKU.RationalComparisons.relative
#print axioms ZilberPink.Coordinates.BKU.RationalComparisons.relative
#check ZilberPink.Coordinates.BKU.RelativeComparisons.rational
#print axioms ZilberPink.Coordinates.BKU.RelativeComparisons.rational
#check ZilberPink.Coordinates.BKU.of_network_and_bands
#print axioms ZilberPink.Coordinates.BKU.of_network_and_bands
#check ZilberPink.Coordinates.BKU.of_summands_and_bands
#print axioms ZilberPink.Coordinates.BKU.of_summands_and_bands
#check ZilberPink.Coordinates.BKU.of_realizations_and_bands
#print axioms ZilberPink.Coordinates.BKU.of_realizations_and_bands
#check ZilberPink.Coordinates.BKU.relativeComparisons_iff
#print axioms ZilberPink.Coordinates.BKU.relativeComparisons_iff
#check ZilberPink.Coordinates.BKU.relativeComparisons_iff_conjecture
#print axioms ZilberPink.Coordinates.BKU.relativeComparisons_iff_conjecture
#check ZilberPink.Coordinates.not_arithmeticPowerComparisons
#print axioms ZilberPink.Coordinates.not_arithmeticPowerComparisons
#check ZilberPink.Coordinates.stablePowerFiniteness_iff_rational
#print axioms ZilberPink.Coordinates.stablePowerFiniteness_iff_rational
#check ZilberPink.Coordinates.stablePowerFiniteness_of_moving
#print axioms ZilberPink.Coordinates.stablePowerFiniteness_of_moving
#check ZilberPink.Coordinates.subpower_threshold_iff
#print axioms ZilberPink.Coordinates.subpower_threshold_iff
#check ZilberPink.Coordinates.CurveAndHigherPowers.finiteOptima
#print axioms ZilberPink.Coordinates.CurveAndHigherPowers.finiteOptima
#check ZilberPink.Coordinates.CurveAndHigherPowers.arithmeticFiniteness
#print axioms ZilberPink.Coordinates.CurveAndHigherPowers.arithmeticFiniteness
#check ZilberPink.Coordinates.RemainingRealizations.compare
#print axioms ZilberPink.Coordinates.RemainingRealizations.compare
#check ZilberPink.Coordinates.AlgebraicSlope.fixedEnd_rank
#print axioms ZilberPink.Coordinates.AlgebraicSlope.fixedEnd_rank
#check ZilberPink.Coordinates.AlgebraicSlope.not_first_measurement
#print axioms ZilberPink.Coordinates.AlgebraicSlope.not_first_measurement
#check ZilberPink.Coordinates.AlgebraicSlope.not_comparedPowers
#print axioms ZilberPink.Coordinates.AlgebraicSlope.not_comparedPowers
#check ZilberPink.Coordinates.Variation.MarkedGraph.tangent_le_of_algebraic_flag
#print axioms ZilberPink.Coordinates.Variation.MarkedGraph.tangent_le_of_algebraic_flag
#check ZilberPink.Coordinates.Variation.MarkedGraph.point_rank_zero_of_algebraic_flag
#print axioms ZilberPink.Coordinates.Variation.MarkedGraph.point_rank_zero_of_algebraic_flag
#check ZilberPink.Coordinates.Variation.HasDisplacedPatches.rank_zero_of_algebraic_flag
#print axioms ZilberPink.Coordinates.Variation.HasDisplacedPatches.rank_zero_of_algebraic_flag
#check ZilberPink.Coordinates.Variation.MeasurementEstimates.rank_zero_of_algebraic_flag
#print axioms ZilberPink.Coordinates.Variation.MeasurementEstimates.rank_zero_of_algebraic_flag
#check ZilberPink.Coordinates.Variation.exists_simultaneous_max
#print axioms ZilberPink.Coordinates.Variation.exists_simultaneous_max
#check ZilberPink.Coordinates.Variation.FullMonodromyLie.exists_generic_freeze
#print axioms ZilberPink.Coordinates.Variation.FullMonodromyLie.exists_generic_freeze
#check ZilberPink.Coordinates.Variation.FullMonodromyLie.exists_freeze_optima
#print axioms ZilberPink.Coordinates.Variation.FullMonodromyLie.exists_freeze_optima
#check ZilberPink.Coordinates.Variation.FullMonodromyLie.exists_freeze_not_dropJets
#print axioms ZilberPink.Coordinates.Variation.FullMonodromyLie.exists_freeze_not_dropJets
#check ZilberPink.Coordinates.Variation.shortPointBits_on_curve
#print axioms ZilberPink.Coordinates.Variation.shortPointBits_on_curve
#check ZilberPink.Coordinates.Variation.arithmetic_optima_subset_on_curve
#print axioms ZilberPink.Coordinates.Variation.arithmetic_optima_subset_on_curve
#check ZilberPink.Coordinates.Variation.LoopMap.optima_subset_of_full
#print axioms ZilberPink.Coordinates.Variation.LoopMap.optima_subset_of_full
#check ZilberPink.Coordinates.Variation.OptimumBands.intrinsic
#print axioms ZilberPink.Coordinates.Variation.OptimumBands.intrinsic
#check ZilberPink.Coordinates.Variation.OptimumBands.witnesses
#print axioms ZilberPink.Coordinates.Variation.OptimumBands.witnesses
#check ZilberPink.Coordinates.Variation.optimumBands_of_finite
#print axioms ZilberPink.Coordinates.Variation.optimumBands_of_finite
#check ZilberPink.Coordinates.Variation.OptimumJetPatches.charts
#print axioms ZilberPink.Coordinates.Variation.OptimumJetPatches.charts
#check ZilberPink.Coordinates.Variation.HasArithmeticCharts.optimumJets
#print axioms ZilberPink.Coordinates.Variation.HasArithmeticCharts.optimumJets
#check ZilberPink.Coordinates.Variation.RelativeJetPatches.optima
#print axioms ZilberPink.Coordinates.Variation.RelativeJetPatches.optima
#check ZilberPink.Coordinates.Variation.OptimumJetPatches.mem_arithmetic_limit
#print axioms ZilberPink.Coordinates.Variation.OptimumJetPatches.mem_arithmetic_limit
#check ZilberPink.Coordinates.Variation.OptimumJetPatches.optima_eq_arithmetic
#print axioms ZilberPink.Coordinates.Variation.OptimumJetPatches.optima_eq_arithmetic
#check ZilberPink.Coordinates.Variation.HasPointHeightWitnesses.of_strictDefect
#print axioms ZilberPink.Coordinates.Variation.HasPointHeightWitnesses.of_strictDefect
#check ZilberPink.Coordinates.Variation.ArithmeticPatch.exists_jet_comparison_rank
#print axioms ZilberPink.Coordinates.Variation.ArithmeticPatch.exists_jet_comparison_rank
#check ZilberPink.Coordinates.Variation.ArithmeticPatch.exclude_sheet_samples_rank
#print axioms ZilberPink.Coordinates.Variation.ArithmeticPatch.exclude_sheet_samples_rank
#check ZilberPink.Coordinates.Variation.ArithmeticPatch.Representative.component_inside
#print axioms ZilberPink.Coordinates.Variation.ArithmeticPatch.Representative.component_inside
#check ZilberPink.Coordinates.Variation.ArithmeticPatch.rankTest_of_finite
#print axioms ZilberPink.Coordinates.Variation.ArithmeticPatch.rankTest_of_finite
#check ZilberPink.Coordinates.ModelObj.finite_descent_of_optimum_patches
#print axioms ZilberPink.Coordinates.ModelObj.finite_descent_of_optimum_patches
#check ZilberPink.Coordinates.ModelObj.finite_descent_of_relative_jets
#print axioms ZilberPink.Coordinates.ModelObj.finite_descent_of_relative_jets
#check ZilberPink.Coordinates.AffinePrincipal.finite_budget_points
#print axioms ZilberPink.Coordinates.AffinePrincipal.finite_budget_points
#check ZilberPink.Coordinates.AffinePrincipal.ControlledPaths.shortPointBits_iff_bands
#print axioms ZilberPink.Coordinates.AffinePrincipal.ControlledPaths.shortPointBits_iff_bands
#check ZilberPink.Coordinates.AffinePrincipal.ControlledPaths.finite_descent_of_bands
#print axioms ZilberPink.Coordinates.AffinePrincipal.ControlledPaths.finite_descent_of_bands
#check ZilberPink.Coordinates.AffinePrincipal.ControlledPaths.finite_descent_of_optimumTest
#print axioms ZilberPink.Coordinates.AffinePrincipal.ControlledPaths.finite_descent_of_optimumTest
#check ZilberPink.Coordinates.AffinePrincipal.ControlledPaths.optimumTest_iff
#print axioms ZilberPink.Coordinates.AffinePrincipal.ControlledPaths.optimumTest_iff
#check ZilberPink.Coordinates.AffinePrincipal.ControlledPaths.optimumTest_of_bands
#print axioms ZilberPink.Coordinates.AffinePrincipal.ControlledPaths.optimumTest_of_bands
#check ZilberPink.Legendre.Reciprocal.moving_optimum_tests
#print axioms ZilberPink.Legendre.Reciprocal.moving_optimum_tests
#check ZilberPink.Legendre.Reciprocal.fixed_factor_obstruction
#print axioms ZilberPink.Legendre.Reciprocal.fixed_factor_obstruction
#check ZilberPink.Coordinates.Tensor.BKUDetector.short_or_congruent
#print axioms ZilberPink.Coordinates.Tensor.BKUDetector.short_or_congruent
#check ZilberPink.Coordinates.Tensor.BKUDetector.short_of_bands
#print axioms ZilberPink.Coordinates.Tensor.BKUDetector.short_of_bands
#check ZilberPink.Coordinates.Tensor.BKUDetector.point_detects
#print axioms ZilberPink.Coordinates.Tensor.BKUDetector.point_detects
#check ZilberPink.Coordinates.Tensor.BKUDetector.lie_of_fixedMod
#print axioms ZilberPink.Coordinates.Tensor.BKUDetector.lie_of_fixedMod
#check ZilberPink.Coordinates.Tensor.BKUDetector.coarse_separation
#print axioms ZilberPink.Coordinates.Tensor.BKUDetector.coarse_separation
#check ZilberPink.Coordinates.Variation.ShortPointBits.of_bandLoss
#print axioms ZilberPink.Coordinates.Variation.ShortPointBits.of_bandLoss
#check ZilberPink.Coordinates.Variation.near_localVectorDetection
#print axioms ZilberPink.Coordinates.Variation.near_localVectorDetection
#check ZilberPink.Coordinates.Variation.localVectorBits_iff_marked
#print axioms ZilberPink.Coordinates.Variation.localVectorBits_iff_marked
#check ZilberPink.Coordinates.Variation.competitorPointBits_iff_short
#print axioms ZilberPink.Coordinates.Variation.competitorPointBits_iff_short
#check ZilberPink.Coordinates.Variation.visiblePointBits_iff_short
#print axioms ZilberPink.Coordinates.Variation.visiblePointBits_iff_short
#check ZilberPink.Coordinates.PunctureChain.exists_cost
#print axioms ZilberPink.Coordinates.PunctureChain.exists_cost
#check ZilberPink.Coordinates.PunctureChain.secant_punctures
#print axioms ZilberPink.Coordinates.PunctureChain.secant_punctures
#check ZilberPink.Coordinates.Variation.metricPath_punctures
#print axioms ZilberPink.Coordinates.Variation.metricPath_punctures
#check ZilberPink.Coordinates.AffinePrincipal.metricPath_log
#print axioms ZilberPink.Coordinates.AffinePrincipal.metricPath_log
#check ZilberPink.Coordinates.AffinePrincipal.exists_controlledPaths
#print axioms ZilberPink.Coordinates.AffinePrincipal.exists_controlledPaths
#check ZilberPink.Coordinates.AffinePrincipal.ControlledPaths.diagonal
#print axioms ZilberPink.Coordinates.AffinePrincipal.ControlledPaths.diagonal
#check ZilberPink.Coordinates.AffinePrincipal.ControlledPaths.transported_height
#print axioms ZilberPink.Coordinates.AffinePrincipal.ControlledPaths.transported_height
#check ZilberPink.Coordinates.AffinePrincipal.ControlledPaths.arithmetic_height
#print axioms ZilberPink.Coordinates.AffinePrincipal.ControlledPaths.arithmetic_height
#check ZilberPink.Coordinates.AffinePrincipal.ControlledPaths.point_height
#print axioms ZilberPink.Coordinates.AffinePrincipal.ControlledPaths.point_height
#check ZilberPink.Coordinates.AffinePrincipal.ControlledPaths.marked_bits
#print axioms ZilberPink.Coordinates.AffinePrincipal.ControlledPaths.marked_bits
#check ZilberPink.Coordinates.Tensor.BKUDetector.short_of_pointHeight
#print axioms ZilberPink.Coordinates.Tensor.BKUDetector.short_of_pointHeight
#check ZilberPink.Coordinates.AffinePrincipal.ControlledPaths.shortPointBits_iff
#print axioms ZilberPink.Coordinates.AffinePrincipal.ControlledPaths.shortPointBits_iff
#check ZilberPink.Coordinates.AffinePrincipal.ControlledPaths.markedMetric
#print axioms ZilberPink.Coordinates.AffinePrincipal.ControlledPaths.markedMetric
#check ZilberPink.Coordinates.AffinePrincipal.ControlledPaths.motionEscapeTest_iff
#print axioms ZilberPink.Coordinates.AffinePrincipal.ControlledPaths.motionEscapeTest_iff
#check ZilberPink.Coordinates.BKU.rationalComparisons_iff_chosen
#print axioms ZilberPink.Coordinates.BKU.rationalComparisons_iff_chosen
#check ZilberPink.Coordinates.BKU.of_chosen_comparisons
#print axioms ZilberPink.Coordinates.BKU.of_chosen_comparisons
#check ZilberPink.Fuchsian.Infinitesimal.TraceEvidence.moment_eq
#print axioms ZilberPink.Fuchsian.Infinitesimal.TraceEvidence.moment_eq
#check ZilberPink.Fuchsian.Infinitesimal.TraceEvidence.exists_net
#print axioms ZilberPink.Fuchsian.Infinitesimal.TraceEvidence.exists_net
#check ZilberPink.Fuchsian.Infinitesimal.TraceEvidence.Net.solution_iff_moments
#print axioms ZilberPink.Fuchsian.Infinitesimal.TraceEvidence.Net.solution_iff_moments
#check ZilberPink.Fuchsian.Infinitesimal.TraceEvidence.Net.Samples.bias_eq
#print axioms ZilberPink.Fuchsian.Infinitesimal.TraceEvidence.Net.Samples.bias_eq
#check ZilberPink.Fuchsian.Infinitesimal.TraceEvidence.Net.approximates_iff
#print axioms ZilberPink.Fuchsian.Infinitesimal.TraceEvidence.Net.approximates_iff
#check ZilberPink.Fuchsian.Infinitesimal.TraceEvidence.Track.defect
#print axioms ZilberPink.Fuchsian.Infinitesimal.TraceEvidence.Track.defect
#check ZilberPink.Fuchsian.Infinitesimal.TraceEvidence.Track.estimate
#print axioms ZilberPink.Fuchsian.Infinitesimal.TraceEvidence.Track.estimate
#check ZilberPink.Fuchsian.Infinitesimal.TraceEvidence.Net.uniform_estimate
#print axioms ZilberPink.Fuchsian.Infinitesimal.TraceEvidence.Net.uniform_estimate
#check ZilberPink.Fuchsian.Infinitesimal.TraceEvidence.Net.smallErrors_iff_solution
#print axioms ZilberPink.Fuchsian.Infinitesimal.TraceEvidence.Net.smallErrors_iff_solution
#check ZilberPink.Fuchsian.Infinitesimal.TraceEvidence.Net.passes_iff_integral
#print axioms ZilberPink.Fuchsian.Infinitesimal.TraceEvidence.Net.passes_iff_integral
#check ZilberPink.Fuchsian.Infinitesimal.TraceEvidence.Net.passes_iff_periods
#print axioms ZilberPink.Fuchsian.Infinitesimal.TraceEvidence.Net.passes_iff_periods
#check ZilberPink.Fuchsian.Infinitesimal.TraceEvidence.Net.obstruction
#print axioms ZilberPink.Fuchsian.Infinitesimal.TraceEvidence.Net.obstruction
#check ZilberPink.Fuchsian.Infinitesimal.TraceEvidence.network_iff_integral
#print axioms ZilberPink.Fuchsian.Infinitesimal.TraceEvidence.network_iff_integral
#check ZilberPink.Fuchsian.Infinitesimal.TraceEvidence.analyticZilberPink_iff_rational_of_network
#print axioms ZilberPink.Fuchsian.Infinitesimal.TraceEvidence.analyticZilberPink_iff_rational_of_network
#check ZilberPink.Fuchsian.Infinitesimal.TraceEvidence.AlgebraicGerm.drift
#print axioms ZilberPink.Fuchsian.Infinitesimal.TraceEvidence.AlgebraicGerm.drift
#check ZilberPink.Fuchsian.Infinitesimal.TraceEvidence.Scalar.algebraicGerm
#print axioms ZilberPink.Fuchsian.Infinitesimal.TraceEvidence.Scalar.algebraicGerm
#check ZilberPink.Fuchsian.Infinitesimal.TraceEvidence.Form.arithmetic_derivative
#print axioms ZilberPink.Fuchsian.Infinitesimal.TraceEvidence.Form.arithmetic_derivative
#check ZilberPink.Fuchsian.Infinitesimal.TraceEvidence.Form.solves
#print axioms ZilberPink.Fuchsian.Infinitesimal.TraceEvidence.Form.solves
#check ZilberPink.Fuchsian.Infinitesimal.TraceEvidence.project_correction
#print axioms ZilberPink.Fuchsian.Infinitesimal.TraceEvidence.project_correction
#check ZilberPink.Fuchsian.Infinitesimal.TraceEvidence.Data.Restricts.formula
#print axioms ZilberPink.Fuchsian.Infinitesimal.TraceEvidence.Data.Restricts.formula
#check ZilberPink.Fuchsian.Infinitesimal.TraceEvidence.Data.solves
#print axioms ZilberPink.Fuchsian.Infinitesimal.TraceEvidence.Data.solves
#check ZilberPink.Fuchsian.Infinitesimal.TraceEvidence.Net.Presentation.passes
#print axioms ZilberPink.Fuchsian.Infinitesimal.TraceEvidence.Net.Presentation.passes
#check ZilberPink.Fuchsian.Infinitesimal.TraceEvidence.descent
#print axioms ZilberPink.Fuchsian.Infinitesimal.TraceEvidence.descent
#check ZilberPink.Fuchsian.Infinitesimal.TraceEvidence.Summand.solution
#print axioms ZilberPink.Fuchsian.Infinitesimal.TraceEvidence.Summand.solution
#check ZilberPink.Fuchsian.Infinitesimal.TraceEvidence.Summand.passes
#print axioms ZilberPink.Fuchsian.Infinitesimal.TraceEvidence.Summand.passes
#check ZilberPink.Fuchsian.Infinitesimal.TraceEvidence.Summand.integral
#print axioms ZilberPink.Fuchsian.Infinitesimal.TraceEvidence.Summand.integral
#check ZilberPink.Fuchsian.Infinitesimal.TraceEvidence.Geometric.integral
#print axioms ZilberPink.Fuchsian.Infinitesimal.TraceEvidence.Geometric.integral
#check ZilberPink.Fuchsian.Infinitesimal.TraceEvidence.Realized.omits
#print axioms ZilberPink.Fuchsian.Infinitesimal.TraceEvidence.Realized.omits
#check ZilberPink.Fuchsian.Infinitesimal.TraceEvidence.integral_of_geometric
#print axioms ZilberPink.Fuchsian.Infinitesimal.TraceEvidence.integral_of_geometric
#check ZilberPink.Fuchsian.Infinitesimal.TraceEvidence.analyticZilberPink_iff_rational_of_geometric
#print axioms ZilberPink.Fuchsian.Infinitesimal.TraceEvidence.analyticZilberPink_iff_rational_of_geometric
#check ZilberPink.Coordinates.Variation.HasArithmeticCharts.frozenPair
#print axioms ZilberPink.Coordinates.Variation.HasArithmeticCharts.frozenPair
#check ZilberPink.Coordinates.Variation.ArithmeticPatch.rankJetTest_iff_defined_point
#print axioms ZilberPink.Coordinates.Variation.ArithmeticPatch.rankJetTest_iff_defined_point
#check ZilberPink.Coordinates.Variation.ArithmeticPatch.Representative.obstruction_of_optimal_point
#print axioms ZilberPink.Coordinates.Variation.ArithmeticPatch.Representative.obstruction_of_optimal_point
#check ZilberPink.Legendre.DisjointCusp.finite_curve_of_two_moving
#print axioms ZilberPink.Legendre.DisjointCusp.finite_curve_of_two_moving
#check ZilberPink.Legendre.Factors.Parameters.finiteOptima_frozen_two
#print axioms ZilberPink.Legendre.Factors.Parameters.finiteOptima_frozen_two
#check ZilberPink.Legendre.Reciprocal.finiteOptima_frozen_system
#print axioms ZilberPink.Legendre.Reciprocal.finiteOptima_frozen_system
#check ZilberPink.Legendre.Reciprocal.finiteOptima_frozen_moving
#print axioms ZilberPink.Legendre.Reciprocal.finiteOptima_frozen_moving
#print ZilberPink.Coordinates.BKU.Conjecture
#print ZilberPink.Coordinates.BKU.atypical
#print ZilberPink.Coordinates.BKU.Dimensions
#print ZilberPink.Coordinates.BKU.RationalComparisons
#print ZilberPink.Coordinates.IntegralHodgeLocusConjecture
#print ZilberPink.Coordinates.AllLevelLocusConjecture
#print ZilberPink.Coordinates.LocusAtLevel
#print ZilberPink.Coordinates.Tensor.BKUDetector.Short
#print ZilberPink.Coordinates.Variation.ShortPointBits
#print ZilberPink.Coordinates.Variation.LowShortDetectors
#print ZilberPink.Coordinates.ShortPower.MovingMatch
#print ZilberPink.Coordinates.Variation.placedPeriodPreimage
#print ZilberPink.Coordinates.Variation.specialPeriodClosure
#print ZilberPink.Legendre.RealCM.Boundary.Covered
#print ZilberPink.Legendre.RealCM.Boundary.Narrow
#print ZilberPink.RiemannCover.LineProjection
#check ZilberPink.Coordinates.BKU.mem_atypical_iff
#print axioms ZilberPink.Coordinates.BKU.mem_atypical_iff
#check ZilberPink.Coordinates.BKU.closed_iff_maximal
#print axioms ZilberPink.Coordinates.BKU.closed_iff_maximal
#check ZilberPink.Coordinates.BKU.dimensions_iff
#print axioms ZilberPink.Coordinates.BKU.dimensions_iff
#check ZilberPink.Coordinates.BKU.atypical_eq
#print axioms ZilberPink.Coordinates.BKU.atypical_eq
#check ZilberPink.Coordinates.BKU.Conjecture.points
#print axioms ZilberPink.Coordinates.BKU.Conjecture.points
#check ZilberPink.Coordinates.BKU.conjecture_iff_analytic
#print axioms ZilberPink.Coordinates.BKU.conjecture_iff_analytic
#check ZilberPink.Coordinates.BKU.conjecture_iff_projectors
#print axioms ZilberPink.Coordinates.BKU.conjecture_iff_projectors
#check ZilberPink.Coordinates.BKU.of_projectors
#print axioms ZilberPink.Coordinates.BKU.of_projectors
#check ZilberPink.Coordinates.BKU.of_arithmetic
#print axioms ZilberPink.Coordinates.BKU.of_arithmetic
#check ZilberPink.Coordinates.BKU.of_comparisons
#print axioms ZilberPink.Coordinates.BKU.of_comparisons
#check ZilberPink.Coordinates.BKU.of_rational_comparisons
#print axioms ZilberPink.Coordinates.BKU.of_rational_comparisons
#check ZilberPink.Coordinates.BKU.algebraic_iff
#print axioms ZilberPink.Coordinates.BKU.algebraic_iff
#check ZilberPink.Coordinates.BKU.allLevels_iff
#print axioms ZilberPink.Coordinates.BKU.allLevels_iff
#check ZilberPink.Coordinates.BKU.Conjecture.locus
#print axioms ZilberPink.Coordinates.BKU.Conjecture.locus
#check ZilberPink.Coordinates.BKU.small_or_full
#print axioms ZilberPink.Coordinates.BKU.small_or_full
#check ZilberPink.Coordinates.BKU.of_finiteOptima
#print axioms ZilberPink.Coordinates.BKU.of_finiteOptima
#check ZilberPink.Coordinates.BKU.split_ternary
#print axioms ZilberPink.Coordinates.BKU.split_ternary
#check ZilberPink.Coordinates.BKU.analytic_empty
#print axioms ZilberPink.Coordinates.BKU.analytic_empty
#check ZilberPink.Coordinates.BKU.proper_empty
#print axioms ZilberPink.Coordinates.BKU.proper_empty
#check ZilberPink.Coordinates.BKU.algebraic_empty
#print axioms ZilberPink.Coordinates.BKU.algebraic_empty
#check ZilberPink.Coordinates.BKU.rank_le_two
#print axioms ZilberPink.Coordinates.BKU.rank_le_two
#check ZilberPink.Coordinates.maximal_inside_locus
#print axioms ZilberPink.Coordinates.maximal_inside_locus
#check ZilberPink.Coordinates.closed_locus_iff_finite
#print axioms ZilberPink.Coordinates.closed_locus_iff_finite
#check ZilberPink.Coordinates.closed_analytic_locus_iff
#print axioms ZilberPink.Coordinates.closed_analytic_locus_iff
#check ZilberPink.Coordinates.locusAtLevel_iff_finite
#print axioms ZilberPink.Coordinates.locusAtLevel_iff_finite
#check ZilberPink.Coordinates.locusAtLevel_iff_closed
#print axioms ZilberPink.Coordinates.locusAtLevel_iff_closed
#check ZilberPink.Coordinates.exists_generic_level_iff
#print axioms ZilberPink.Coordinates.exists_generic_level_iff
#check ZilberPink.Coordinates.integralHodgeLocusConjecture_iff
#print axioms ZilberPink.Coordinates.integralHodgeLocusConjecture_iff
#check ZilberPink.Coordinates.integralHodgeLocusConjecture_of_estimates
#print axioms ZilberPink.Coordinates.integralHodgeLocusConjecture_of_estimates
#check ZilberPink.Coordinates.integralHodgeLocusConjecture_of_arithmetic
#print axioms ZilberPink.Coordinates.integralHodgeLocusConjecture_of_arithmetic
#check ZilberPink.Coordinates.integralHodgeLocusConjecture_of_comparisons
#print axioms ZilberPink.Coordinates.integralHodgeLocusConjecture_of_comparisons
#check ZilberPink.Coordinates.allLevelLocusConjecture_iff
#print axioms ZilberPink.Coordinates.allLevelLocusConjecture_iff
#check ZilberPink.Coordinates.locusAtLevel_of_periodZero
#print axioms ZilberPink.Coordinates.locusAtLevel_of_periodZero
#check ZilberPink.Coordinates.IrreducibleFactors.decompose_nodup
#print axioms ZilberPink.Coordinates.IrreducibleFactors.decompose_nodup
#check ZilberPink.Coordinates.Variation.atypicalBySheaf_ne_univ
#print axioms ZilberPink.Coordinates.Variation.atypicalBySheaf_ne_univ
#check ZilberPink.Coordinates.Variation.AlgebraicPeriodFactor.atypical_ne_univ
#print axioms ZilberPink.Coordinates.Variation.AlgebraicPeriodFactor.atypical_ne_univ
#check ZilberPink.Coordinates.Variation.AlgebraicPeriodFactor.closed_atypical_iff
#print axioms ZilberPink.Coordinates.Variation.AlgebraicPeriodFactor.closed_atypical_iff
#check ZilberPink.Coordinates.Variation.isClosed_placedPeriodPreimage
#print axioms ZilberPink.Coordinates.Variation.isClosed_placedPeriodPreimage
#check ZilberPink.Coordinates.Variation.pathSpecial_iff_maximal_placedPeriodPreimage
#print axioms ZilberPink.Coordinates.Variation.pathSpecial_iff_maximal_placedPeriodPreimage
#check ZilberPink.Coordinates.Variation.placedSubdomain_isLeast
#print axioms ZilberPink.Coordinates.Variation.placedSubdomain_isLeast
#check ZilberPink.Coordinates.Variation.specialPeriodClosure_eq
#print axioms ZilberPink.Coordinates.Variation.specialPeriodClosure_eq
#check ZilberPink.Coordinates.Variation.isClosed_preimage_specialPeriodClosure
#print axioms ZilberPink.Coordinates.Variation.isClosed_preimage_specialPeriodClosure
#check ZilberPink.Coordinates.Variation.pathSpecial_iff_component_specialPeriodClosure
#print axioms ZilberPink.Coordinates.Variation.pathSpecial_iff_component_specialPeriodClosure
#check ZilberPink.Coordinates.ShortPower.MovingMatch.representation
#print axioms ZilberPink.Coordinates.ShortPower.MovingMatch.representation
#check ZilberPink.Coordinates.ShortPower.Test.of_movingMatch
#print axioms ZilberPink.Coordinates.ShortPower.Test.of_movingMatch
#check ZilberPink.Coordinates.ShortPower.MovingMatch.plus
#print axioms ZilberPink.Coordinates.ShortPower.MovingMatch.plus
#check ZilberPink.Coordinates.ShortPower.MovingMatch.sum
#print axioms ZilberPink.Coordinates.ShortPower.MovingMatch.sum
#check ZilberPink.Coordinates.ShortPower.MovingMatch.of_fixed
#print axioms ZilberPink.Coordinates.ShortPower.MovingMatch.of_fixed
#check ZilberPink.Coordinates.ShortPower.MovingMatch.finite_small
#print axioms ZilberPink.Coordinates.ShortPower.MovingMatch.finite_small
#check ZilberPink.Coordinates.ShortPower.MovingMatch.pull
#print axioms ZilberPink.Coordinates.ShortPower.MovingMatch.pull
#check ZilberPink.Coordinates.ShortPower.MovingMatch.finite_input
#print axioms ZilberPink.Coordinates.ShortPower.MovingMatch.finite_input
#check ZilberPink.Legendre.Factors.finite_of_moving_match
#print axioms ZilberPink.Legendre.Factors.finite_of_moving_match
#check ZilberPink.Legendre.Factors.finite_input_of_moving_match
#print axioms ZilberPink.Legendre.Factors.finite_input_of_moving_match
#check ZilberPink.Legendre.Factors.PointEllipticThrough.movingMatch
#print axioms ZilberPink.Legendre.Factors.PointEllipticThrough.movingMatch
#check ZilberPink.Legendre.Reciprocal.zeroPeriods_germ_failure
#print axioms ZilberPink.Legendre.Reciprocal.zeroPeriods_germ_failure
#check ZilberPink.Legendre.Reciprocal.dense_one
#print axioms ZilberPink.Legendre.Reciprocal.dense_one
#check ZilberPink.Legendre.Reciprocal.short_pull
#print axioms ZilberPink.Legendre.Reciprocal.short_pull
#check ZilberPink.Legendre.Reciprocal.threshold_sharp
#print axioms ZilberPink.Legendre.Reciprocal.threshold_sharp
#check ZilberPink.Fuchsian.SpinSquare.Dimension.finite_of_moving_elliptic
#print axioms ZilberPink.Fuchsian.SpinSquare.Dimension.finite_of_moving_elliptic
#check ZilberPink.Fuchsian.SpinSquare.Dimension.TernaryIdeals.movingMatch
#print axioms ZilberPink.Fuchsian.SpinSquare.Dimension.TernaryIdeals.movingMatch
#check ZilberPink.Fuchsian.SpinSquare.Dimension.TernaryIdeals.finite_of_period
#print axioms ZilberPink.Fuchsian.SpinSquare.Dimension.TernaryIdeals.finite_of_period
#check ZilberPink.Fuchsian.SpinSquare.Dimension.TernaryIdeals.zilberPink_le_two
#print axioms ZilberPink.Fuchsian.SpinSquare.Dimension.TernaryIdeals.zilberPink_le_two
#check ZilberPink.Legendre.RealCM.Boundary.not_identity
#print axioms ZilberPink.Legendre.RealCM.Boundary.not_identity
#check ZilberPink.Legendre.RealCM.Boundary.sample_escapes
#print axioms ZilberPink.Legendre.RealCM.Boundary.sample_escapes
#check ZilberPink.Legendre.RealCM.Boundary.Covered.finite
#print axioms ZilberPink.Legendre.RealCM.Boundary.Covered.finite
#check ZilberPink.Legendre.RealCM.Boundary.Covered.finiteOptima
#print axioms ZilberPink.Legendre.RealCM.Boundary.Covered.finiteOptima
#check ZilberPink.Legendre.RealCM.Boundary.boundary_point
#print axioms ZilberPink.Legendre.RealCM.Boundary.boundary_point
#check ZilberPink.Legendre.RealCM.Boundary.Narrow.finite_off_slices
#print axioms ZilberPink.Legendre.RealCM.Boundary.Narrow.finite_off_slices
#check ZilberPink.Legendre.RealCM.Boundary.Narrow.finite_set
#print axioms ZilberPink.Legendre.RealCM.Boundary.Narrow.finite_set
#check ZilberPink.Legendre.RealCM.Boundary.Narrow.finiteOptima
#print axioms ZilberPink.Legendre.RealCM.Boundary.Narrow.finiteOptima
#check ZilberPink.Legendre.Modular.deriv_J_ne
#print axioms ZilberPink.Legendre.Modular.deriv_J_ne
#check ZilberPink.Legendre.Modular.injOn_frameJ
#print axioms ZilberPink.Legendre.Modular.injOn_frameJ
#check ZilberPink.RiemannCover.LineProjection.specialize_product
#print axioms ZilberPink.RiemannCover.LineProjection.specialize_product
#check ZilberPink.RiemannCover.LineProjection.separate_fiber
#print axioms ZilberPink.RiemannCover.LineProjection.separate_fiber
#check ZilberPink.Coordinates.DomainQuotient.reduce_project
#print axioms ZilberPink.Coordinates.DomainQuotient.reduce_project
#check ZilberPink.Coordinates.DomainQuotient.surjective_reduce
#print axioms ZilberPink.Coordinates.DomainQuotient.surjective_reduce
#check ZilberPink.Coordinates.DomainQuotient.continuous_reduce
#print axioms ZilberPink.Coordinates.DomainQuotient.continuous_reduce
#check ZilberPink.Coordinates.DomainQuotient.isOpenMap_reduce
#print axioms ZilberPink.Coordinates.DomainQuotient.isOpenMap_reduce
#check ZilberPink.Coordinates.DomainQuotient.finite_fiber_reduce
#print axioms ZilberPink.Coordinates.DomainQuotient.finite_fiber_reduce
#check ZilberPink.Coordinates.DomainQuotient.isProperMap_reduce
#print axioms ZilberPink.Coordinates.DomainQuotient.isProperMap_reduce
#check ZilberPink.Coordinates.DomainQuotient.injOn_reduce_of_scalar
#print axioms ZilberPink.Coordinates.DomainQuotient.injOn_reduce_of_scalar
#check ZilberPink.Coordinates.DomainQuotient.isCoveringMapOn_reduce
#print axioms ZilberPink.Coordinates.DomainQuotient.isCoveringMapOn_reduce
#check ZilberPink.Coordinates.ShortPower.Matches.plus
#print axioms ZilberPink.Coordinates.ShortPower.Matches.plus
#check ZilberPink.Coordinates.ShortPower.period_plus_fixed
#print axioms ZilberPink.Coordinates.ShortPower.period_plus_fixed
#check ZilberPink.Coordinates.ShortPower.Test.finite_fixed
#print axioms ZilberPink.Coordinates.ShortPower.Test.finite_fixed
#check ZilberPink.Coordinates.ShortPower.Test.finite_moving
#print axioms ZilberPink.Coordinates.ShortPower.Test.finite_moving
#check ZilberPink.Coordinates.ShortPower.test_iff_fixed
#print axioms ZilberPink.Coordinates.ShortPower.test_iff_fixed
#check ZilberPink.Coordinates.ShortPower.Test.inputs_moving
#print axioms ZilberPink.Coordinates.ShortPower.Test.inputs_moving
#check ZilberPink.Coordinates.ShortPower.Test.finite_represented_fixed
#print axioms ZilberPink.Coordinates.ShortPower.Test.finite_represented_fixed
#check ZilberPink.Coordinates.ShortPower.Inputs.finite_input
#print axioms ZilberPink.Coordinates.ShortPower.Inputs.finite_input
#check ZilberPink.Coordinates.ShortPower.test_iff_plus_fixed
#print axioms ZilberPink.Coordinates.ShortPower.test_iff_plus_fixed
#check ZilberPink.Coordinates.ShortPower.test_iff_moving
#print axioms ZilberPink.Coordinates.ShortPower.test_iff_moving
#check ZilberPink.Coordinates.ShortPower.point_bound_of_pairs
#print axioms ZilberPink.Coordinates.ShortPower.point_bound_of_pairs
#check ZilberPink.Coordinates.ShortPower.densePairs_iff_frozen
#print axioms ZilberPink.Coordinates.ShortPower.densePairs_iff_frozen
#check ZilberPink.Coordinates.ShortPower.test_iff_adjoint_pairs
#print axioms ZilberPink.Coordinates.ShortPower.test_iff_adjoint_pairs
#check ZilberPink.Coordinates.ShortPower.test_iff_moving_pairs
#print axioms ZilberPink.Coordinates.ShortPower.test_iff_moving_pairs
#check ZilberPink.Coordinates.ShortPower.inputs_iff_relative_points
#print axioms ZilberPink.Coordinates.ShortPower.inputs_iff_relative_points
#check ZilberPink.Coordinates.ShortPower.test_iff_relative_pairs
#print axioms ZilberPink.Coordinates.ShortPower.test_iff_relative_pairs
#check ZilberPink.Legendre.Factors.pointEllipticFixedThrough_iff
#print axioms ZilberPink.Legendre.Factors.pointEllipticFixedThrough_iff
#check ZilberPink.Legendre.Factors.pointEllipticFixedThrough_one_iff
#print axioms ZilberPink.Legendre.Factors.pointEllipticFixedThrough_one_iff
#check ZilberPink.Legendre.Factors.PointEllipticFixedThrough.finite_input
#print axioms ZilberPink.Legendre.Factors.PointEllipticFixedThrough.finite_input
#check ZilberPink.Legendre.RealCM.Boundary.slice_identity_of_algebraic_points
#print axioms ZilberPink.Legendre.RealCM.Boundary.slice_identity_of_algebraic_points
#check ZilberPink.Legendre.RealCM.Boundary.slice_identity
#print axioms ZilberPink.Legendre.RealCM.Boundary.slice_identity
#check ZilberPink.Legendre.RealCM.Boundary.identity_on_hull
#print axioms ZilberPink.Legendre.RealCM.Boundary.identity_on_hull
#check ZilberPink.Legendre.RealCM.Boundary.algebraic_slices
#print axioms ZilberPink.Legendre.RealCM.Boundary.algebraic_slices
#check ZilberPink.Legendre.RealCM.Boundary.chartPolynomial_eval
#print axioms ZilberPink.Legendre.RealCM.Boundary.chartPolynomial_eval
#check ZilberPink.Legendre.RealCM.Boundary.exists_root_slices
#print axioms ZilberPink.Legendre.RealCM.Boundary.exists_root_slices
#check ZilberPink.Legendre.RealCM.Boundary.covered_of_directional_products
#print axioms ZilberPink.Legendre.RealCM.Boundary.covered_of_directional_products
#check ZilberPink.Legendre.RealCM.Boundary.covered_of_lower_product
#print axioms ZilberPink.Legendre.RealCM.Boundary.covered_of_lower_product
#check ZilberPink.Legendre.RealCM.Boundary.covered_productLevel
#print axioms ZilberPink.Legendre.RealCM.Boundary.covered_productLevel
#check ZilberPink.Legendre.RealCM.Boundary.finite_productLevel
#print axioms ZilberPink.Legendre.RealCM.Boundary.finite_productLevel
#check ZilberPink.Legendre.RealCM.Boundary.finite_optima_productLevel
#print axioms ZilberPink.Legendre.RealCM.Boundary.finite_optima_productLevel
#check ZilberPink.Legendre.CM.Modular.recurrence
#print axioms ZilberPink.Legendre.CM.Modular.recurrence
#check ZilberPink.Legendre.HeckeExcess.independent
#print axioms ZilberPink.Legendre.HeckeExcess.independent
#check ZilberPink.Legendre.HeckeExcess.polynomial_tests
#print axioms ZilberPink.Legendre.HeckeExcess.polynomial_tests
#check ZilberPink.Legendre.HeckeExcess.real_pair
#print axioms ZilberPink.Legendre.HeckeExcess.real_pair
#check ZilberPink.Legendre.HeckeExcess.fixed_of_real_cover
#print axioms ZilberPink.Legendre.HeckeExcess.fixed_of_real_cover
#check ZilberPink.Legendre.HeckeExcess.Seed.recover_closure
#print axioms ZilberPink.Legendre.HeckeExcess.Seed.recover_closure
#check ZilberPink.Legendre.HeckeExcess.not_free
#print axioms ZilberPink.Legendre.HeckeExcess.not_free
#check ZilberPink.Legendre.HeckeExcess.rank_component
#print axioms ZilberPink.Legendre.HeckeExcess.rank_component
#check ZilberPink.Legendre.HeckeExcess.outputs_bound
#print axioms ZilberPink.Legendre.HeckeExcess.outputs_bound
#check ZilberPink.Legendre.HeckeExcess.subset_of_matches
#print axioms ZilberPink.Legendre.HeckeExcess.subset_of_matches
#check ZilberPink.Legendre.HeckeExcess.exists_test_orbit
#print axioms ZilberPink.Legendre.HeckeExcess.exists_test_orbit
#check ZilberPink.Legendre.HeckeExcess.general_bound
#print axioms ZilberPink.Legendre.HeckeExcess.general_bound
#check ZilberPink.Legendre.HeckeExcess.finite_maximal_varying
#print axioms ZilberPink.Legendre.HeckeExcess.finite_maximal_varying
#check ZilberPink.Legendre.HeckeExcess.finite_strongly_special
#print axioms ZilberPink.Legendre.HeckeExcess.finite_strongly_special
#check ZilberPink.Legendre.HeckeExcess.finite_optimal_varying
#print axioms ZilberPink.Legendre.HeckeExcess.finite_optimal_varying
#check ZilberPink.Legendre.HeckeExcess.finite_strict_varying
#print axioms ZilberPink.Legendre.HeckeExcess.finite_strict_varying
#check ZilberPink.Legendre.HeckeExcess.linear_tests
#print axioms ZilberPink.Legendre.HeckeExcess.linear_tests
#check ZilberPink.Legendre.HeckeExcess.closed_kernel
#print axioms ZilberPink.Legendre.HeckeExcess.closed_kernel
#check ZilberPink.Legendre.HeckeExcess.admissible_constrained
#print axioms ZilberPink.Legendre.HeckeExcess.admissible_constrained
#check ZilberPink.Legendre.HeckeExcess.uniform_bound
#print axioms ZilberPink.Legendre.HeckeExcess.uniform_bound
#check ZilberPink.Legendre.HeckeExcess.finite_special_cover
#print axioms ZilberPink.Legendre.HeckeExcess.finite_special_cover
#check ZilberPink.Legendre.HeckeExcess.degree_slice
#print axioms ZilberPink.Legendre.HeckeExcess.degree_slice
#check ZilberPink.Legendre.HeckeExcess.slice_bad
#print axioms ZilberPink.Legendre.HeckeExcess.slice_bad
#check ZilberPink.Legendre.HeckeExcess.project_zero
#print axioms ZilberPink.Legendre.HeckeExcess.project_zero
#check ZilberPink.Legendre.HeckeExcess.proper_of_dominant
#print axioms ZilberPink.Legendre.HeckeExcess.proper_of_dominant
#check ZilberPink.Legendre.HeckeExcess.proper_of_small
#print axioms ZilberPink.Legendre.HeckeExcess.proper_of_small
#check ZilberPink.Legendre.HeckeExcess.small_bound
#print axioms ZilberPink.Legendre.HeckeExcess.small_bound
#check ZilberPink.Legendre.HeckeExcess.finite_maximal_two_frozen
#print axioms ZilberPink.Legendre.HeckeExcess.finite_maximal_two_frozen
#check ZilberPink.Legendre.HeckeExcess.finite_special_two_frozen
#print axioms ZilberPink.Legendre.HeckeExcess.finite_special_two_frozen
#check ZilberPink.Legendre.HeckeExcess.finite_strict_two_frozen
#print axioms ZilberPink.Legendre.HeckeExcess.finite_strict_two_frozen
#check ZilberPink.Legendre.HeckeExcess.positive_bound
#print axioms ZilberPink.Legendre.HeckeExcess.positive_bound
#check ZilberPink.Legendre.HeckeExcess.positive_strict_bound
#print axioms ZilberPink.Legendre.HeckeExcess.positive_strict_bound
#check ZilberPink.PrimeChart.LocalGenerators.analytic_parameter
#print axioms ZilberPink.PrimeChart.LocalGenerators.analytic_parameter
#check ZilberPink.PrimeChart.LocalGenerators.mem_pow_of_growth
#print axioms ZilberPink.PrimeChart.LocalGenerators.mem_pow_of_growth
#check ZilberPink.PrimeChart.local_dvd_of_analytic
#print axioms ZilberPink.PrimeChart.local_dvd_of_analytic
#check ZilberPink.Coordinates.ProjectiveModel.regular_of_analytic_graph
#print axioms ZilberPink.Coordinates.ProjectiveModel.regular_of_analytic_graph
#check ZilberPink.Coordinates.ProjectiveModel.regular_of_analytic_closed_fibers
#print axioms ZilberPink.Coordinates.ProjectiveModel.regular_of_analytic_closed_fibers
#check ZilberPink.Coordinates.UpperCharts.regular_modularMap
#print axioms ZilberPink.Coordinates.UpperCharts.regular_modularMap
#check ZilberPink.Coordinates.UpperCharts.modularFactor
#print axioms ZilberPink.Coordinates.UpperCharts.modularFactor
#check ZilberPink.Legendre.ModularSquare.Charts.arithmetic_level
#print axioms ZilberPink.Legendre.ModularSquare.Charts.arithmetic_level
#check ZilberPink.Legendre.ModularSquare.Charts.exists_algebraic_factor
#print axioms ZilberPink.Legendre.ModularSquare.Charts.exists_algebraic_factor
#check ZilberPink.Coordinates.Variation.arithmetic_modular_level
#print axioms ZilberPink.Coordinates.Variation.arithmetic_modular_level
#check ZilberPink.Coordinates.Variation.linePeriodFactor
#print axioms ZilberPink.Coordinates.Variation.linePeriodFactor
#check ZilberPink.Coordinates.Variation.exists_rank_two_factor
#print axioms ZilberPink.Coordinates.Variation.exists_rank_two_factor
#check ZilberPink.Coordinates.Variation.dense_rankTwoFactor
#print axioms ZilberPink.Coordinates.Variation.dense_rankTwoFactor
#check ZilberPink.Coordinates.Variation.rankTwoFactor_empty
#print axioms ZilberPink.Coordinates.Variation.rankTwoFactor_empty
#check ZilberPink.Legendre.Modular.exists_quasi
#print axioms ZilberPink.Legendre.Modular.exists_quasi
#check ZilberPink.RiemannCover.LineProjection.NearFiber.interpolate
#print axioms ZilberPink.RiemannCover.LineProjection.NearFiber.interpolate
#check ZilberPink.RiemannCover.LineProjection.NearFiber.interpolant
#print axioms ZilberPink.RiemannCover.LineProjection.NearFiber.interpolant
#check ZilberPink.RiemannCover.LineProjection.exists_coordinates
#print axioms ZilberPink.RiemannCover.LineProjection.exists_coordinates
#check ZilberPink.RiemannCover.LineProjection.algebraic_range
#print axioms ZilberPink.RiemannCover.LineProjection.algebraic_range
#check ZilberPink.Coordinates.ProjectiveModel.regular_of_analytic_growth
#print axioms ZilberPink.Coordinates.ProjectiveModel.regular_of_analytic_growth
#check ZilberPink.Coordinates.Variation.exists_rank_two_projection
#print axioms ZilberPink.Coordinates.Variation.exists_rank_two_projection
#check ZilberPink.Coordinates.Variation.exists_affinePeriodEmbedding
#print axioms ZilberPink.Coordinates.Variation.exists_affinePeriodEmbedding
#check ZilberPink.Coordinates.Variation.exists_factor_of_projection
#print axioms ZilberPink.Coordinates.Variation.exists_factor_of_projection
#check ZilberPink.Coordinates.Variation.exists_factor_of_rank_le_two
#print axioms ZilberPink.Coordinates.Variation.exists_factor_of_rank_le_two
#check ZilberPink.Coordinates.algebraicZilberPink_rank_le_two
#print axioms ZilberPink.Coordinates.algebraicZilberPink_rank_le_two
#check ZilberPink.Coordinates.Tensor.BKUDetector.short_iff_integer_span
#print axioms ZilberPink.Coordinates.Tensor.BKUDetector.short_iff_integer_span
#check ZilberPink.Coordinates.Tensor.BKUDetector.polynomial_height
#print axioms ZilberPink.Coordinates.Tensor.BKUDetector.polynomial_height
#check ZilberPink.Coordinates.Variation.ShortPointBits.of_format
#print axioms ZilberPink.Coordinates.Variation.ShortPointBits.of_format
#check ZilberPink.Coordinates.Variation.ShortPointBits.marked
#print axioms ZilberPink.Coordinates.Variation.ShortPointBits.marked
#check ZilberPink.Coordinates.Variation.LowShortDetectors.marked_polynomial
#print axioms ZilberPink.Coordinates.Variation.LowShortDetectors.marked_polynomial
#check ZilberPink.Coordinates.ModelObj.arithmeticJointFinite_of_short_detectors
#print axioms ZilberPink.Coordinates.ModelObj.arithmeticJointFinite_of_short_detectors
#check ZilberPink.Coordinates.rationalPointTest_of_short_detectors
#print axioms ZilberPink.Coordinates.rationalPointTest_of_short_detectors
#print ZilberPink.Coordinates.IrreducibleFactors.Factor
#print ZilberPink.Coordinates.IrreducibleFactors.ComplexTest
#print ZilberPink.Coordinates.IrreducibleFactors.ArithmeticTest
#print ZilberPink.Coordinates.IrreducibleFactors.exceptional
#print ZilberPink.Coordinates.IrreducibleFactors.cutoff
#print ZilberPink.Coordinates.IrreducibleFactors.EnvelopeTest
#print ZilberPink.Coordinates.PairProjector.Witness
#print ZilberPink.Coordinates.PairProjector.Bound
#print ZilberPink.Coordinates.PairProjector.ComplexEstimate
#print ZilberPink.Coordinates.PairProjector.ArithmeticEstimate
#print ZilberPink.Coordinates.PairProjector.EnvelopeEstimate
#print ZilberPink.Coordinates.PairProjector.ResidualEnvelope
#print ZilberPink.Fuchsian.SpinSquare.Dimension.TernaryIdeals
#print ZilberPink.Fuchsian.SpinSquare.Dimension.NullIdeals
#print ZilberPink.Fuchsian.SpinSquare.Dimension.SplitFiber
#print ZilberPink.Fuchsian.SpinSquare.Dimension.Splits
#print ZilberPink.Coordinates.SpinProduct.FullTernary
#print ZilberPink.Legendre.Factors.EllipticFiber
#print ZilberPink.Fuchsian.SpinSquare.Permuted.ArithFrame
#print ZilberPink.Coordinates.ShortPower.gap
#check ZilberPink.Coordinates.analyticZilberPink_iff_pairProjectors
#print axioms ZilberPink.Coordinates.analyticZilberPink_iff_pairProjectors
#check ZilberPink.Coordinates.genericAlgebraicZilberPink_iff_pairProjectors
#print axioms ZilberPink.Coordinates.genericAlgebraicZilberPink_iff_pairProjectors
#check ZilberPink.Coordinates.algebraicZilberPink_iff_pairProjectors
#print axioms ZilberPink.Coordinates.algebraicZilberPink_iff_pairProjectors
#check ZilberPink.Coordinates.analyticZilberPink_iff_irreducibleEstimates
#print axioms ZilberPink.Coordinates.analyticZilberPink_iff_irreducibleEstimates
#check ZilberPink.Coordinates.IrreducibleFactors.decompose
#print axioms ZilberPink.Coordinates.IrreducibleFactors.decompose
#check ZilberPink.Coordinates.IrreducibleFactors.analytic_iff_complex
#print axioms ZilberPink.Coordinates.IrreducibleFactors.analytic_iff_complex
#check ZilberPink.Coordinates.IrreducibleFactors.arithmetic_iff
#print axioms ZilberPink.Coordinates.IrreducibleFactors.arithmetic_iff
#check ZilberPink.Coordinates.IrreducibleFactors.rational_iff
#print axioms ZilberPink.Coordinates.IrreducibleFactors.rational_iff
#check ZilberPink.Coordinates.IrreducibleFactors.dense_exceptional
#print axioms ZilberPink.Coordinates.IrreducibleFactors.dense_exceptional
#check ZilberPink.Coordinates.IrreducibleFactors.exceptional_empty
#print axioms ZilberPink.Coordinates.IrreducibleFactors.exceptional_empty
#check ZilberPink.Coordinates.PairProjector.point_iff
#print axioms ZilberPink.Coordinates.PairProjector.point_iff
#check ZilberPink.Coordinates.PairProjector.Bound.nonDense
#print axioms ZilberPink.Coordinates.PairProjector.Bound.nonDense
#check ZilberPink.Coordinates.PairProjector.of_finite
#print axioms ZilberPink.Coordinates.PairProjector.of_finite
#check ZilberPink.Coordinates.PairProjector.of_arithmetic
#print axioms ZilberPink.Coordinates.PairProjector.of_arithmetic
#check ZilberPink.Coordinates.PairProjector.arithmetic_iff_estimate
#print axioms ZilberPink.Coordinates.PairProjector.arithmetic_iff_estimate
#check ZilberPink.Coordinates.PairProjector.rational_iff_estimates
#print axioms ZilberPink.Coordinates.PairProjector.rational_iff_estimates
#check ZilberPink.Coordinates.PairProjector.envelope_iff_residual
#print axioms ZilberPink.Coordinates.PairProjector.envelope_iff_residual
#check ZilberPink.Coordinates.PairProjector.rational_iff_residual
#print axioms ZilberPink.Coordinates.PairProjector.rational_iff_residual
#check ZilberPink.Coordinates.PairProjector.analytic_iff_residual
#print axioms ZilberPink.Coordinates.PairProjector.analytic_iff_residual
#check ZilberPink.Coordinates.ShortPower.gap_bounds
#print axioms ZilberPink.Coordinates.ShortPower.gap_bounds
#check ZilberPink.Coordinates.ShortPower.gap_congr
#print axioms ZilberPink.Coordinates.ShortPower.gap_congr
#check ZilberPink.Coordinates.ShortPower.compress
#print axioms ZilberPink.Coordinates.ShortPower.compress
#check ZilberPink.Coordinates.ShortPower.compress_power
#print axioms ZilberPink.Coordinates.ShortPower.compress_power
#check ZilberPink.Coordinates.ShortPower.Matches.short
#print axioms ZilberPink.Coordinates.ShortPower.Matches.short
#check ZilberPink.Coordinates.ShortPower.Matches.finite_of_orbit
#print axioms ZilberPink.Coordinates.ShortPower.Matches.finite_of_orbit
#check ZilberPink.Coordinates.ShortPower.Test.adjoint
#print axioms ZilberPink.Coordinates.ShortPower.Test.adjoint
#check ZilberPink.Coordinates.ShortPower.represented_match
#print axioms ZilberPink.Coordinates.ShortPower.represented_match
#check ZilberPink.Legendre.Factors.EllipticFiber.shortMatch
#print axioms ZilberPink.Legendre.Factors.EllipticFiber.shortMatch
#check ZilberPink.Legendre.Factors.matches_endStandard
#print axioms ZilberPink.Legendre.Factors.matches_endStandard
#check ZilberPink.Legendre.Factors.finite_of_elliptic_fibers
#print axioms ZilberPink.Legendre.Factors.finite_of_elliptic_fibers
#check ZilberPink.Legendre.Factors.PointEllipticThrough.represented
#print axioms ZilberPink.Legendre.Factors.PointEllipticThrough.represented
#check ZilberPink.Fuchsian.SpinSquare.Dimension.SplitFiber.elliptic
#print axioms ZilberPink.Fuchsian.SpinSquare.Dimension.SplitFiber.elliptic
#check ZilberPink.Fuchsian.SpinSquare.Dimension.NullIdeals.isotropic
#print axioms ZilberPink.Fuchsian.SpinSquare.Dimension.NullIdeals.isotropic
#check ZilberPink.Fuchsian.SpinSquare.Dimension.finite_of_split_fibers
#print axioms ZilberPink.Fuchsian.SpinSquare.Dimension.finite_of_split_fibers
#check ZilberPink.Fuchsian.SpinSquare.Dimension.zilberPink_of_split_fibers
#print axioms ZilberPink.Fuchsian.SpinSquare.Dimension.zilberPink_of_split_fibers
#check ZilberPink.Fuchsian.SpinSquare.Dimension.TernaryIdeals.moving_specials
#print axioms ZilberPink.Fuchsian.SpinSquare.Dimension.TernaryIdeals.moving_specials
#check ZilberPink.Fuchsian.SpinSquare.Dimension.TernaryIdeals.arithmetic_specials
#print axioms ZilberPink.Fuchsian.SpinSquare.Dimension.TernaryIdeals.arithmetic_specials
#check ZilberPink.Fuchsian.SpinSquare.Dimension.TernaryIdeals.represented_specials
#print axioms ZilberPink.Fuchsian.SpinSquare.Dimension.TernaryIdeals.represented_specials
#check ZilberPink.Fuchsian.SpinSquare.Dimension.TernaryIdeals.filling_specials
#print axioms ZilberPink.Fuchsian.SpinSquare.Dimension.TernaryIdeals.filling_specials
#check ZilberPink.Fuchsian.SpinSquare.Dimension.TernaryIdeals.line_full
#print axioms ZilberPink.Fuchsian.SpinSquare.Dimension.TernaryIdeals.line_full
#check ZilberPink.Fuchsian.SpinSquare.Dimension.TernaryIdeals.line_moving
#print axioms ZilberPink.Fuchsian.SpinSquare.Dimension.TernaryIdeals.line_moving
#check ZilberPink.Fuchsian.SpinSquare.Dimension.TernaryIdeals.splitFiber
#print axioms ZilberPink.Fuchsian.SpinSquare.Dimension.TernaryIdeals.splitFiber
#check ZilberPink.Fuchsian.SpinSquare.Dimension.TernaryIdeals.finite_moving_le_six
#print axioms ZilberPink.Fuchsian.SpinSquare.Dimension.TernaryIdeals.finite_moving_le_six
#check ZilberPink.Fuchsian.SpinSquare.Dimension.TernaryIdeals.finite_full_le_six
#print axioms ZilberPink.Fuchsian.SpinSquare.Dimension.TernaryIdeals.finite_full_le_six
#check ZilberPink.Fuchsian.SpinSquare.Dimension.TernaryIdeals.zilberPink_le_six
#print axioms ZilberPink.Fuchsian.SpinSquare.Dimension.TernaryIdeals.zilberPink_le_six
#check ZilberPink.Fuchsian.SpinSquare.Drift.zero_germ
#print axioms ZilberPink.Fuchsian.SpinSquare.Drift.zero_germ
#check ZilberPink.Fuchsian.SpinSquare.Sample.step_germ
#print axioms ZilberPink.Fuchsian.SpinSquare.Sample.step_germ
#check ZilberPink.Fuchsian.SpinSquare.Permuted.arithFrame_of_ternary
#print axioms ZilberPink.Fuchsian.SpinSquare.Permuted.arithFrame_of_ternary
#check ZilberPink.Fuchsian.SpinSquare.Permuted.algebraic_of_ternary_drop
#print axioms ZilberPink.Fuchsian.SpinSquare.Permuted.algebraic_of_ternary_drop
#check ZilberPink.Fuchsian.SpinSquare.Permuted.moving_specials
#print axioms ZilberPink.Fuchsian.SpinSquare.Permuted.moving_specials
#check ZilberPink.Fuchsian.SpinSquare.Permuted.BetweenBlocks.comparison
#print axioms ZilberPink.Fuchsian.SpinSquare.Permuted.BetweenBlocks.comparison
#check ZilberPink.Fuchsian.SpinSquare.Permuted.BetweenBlocks.persists
#print axioms ZilberPink.Fuchsian.SpinSquare.Permuted.BetweenBlocks.persists
#check ZilberPink.Fuchsian.SpinSquare.Permuted.ArithFrame.inner
#print axioms ZilberPink.Fuchsian.SpinSquare.Permuted.ArithFrame.inner
#check ZilberPink.Fuchsian.SpinSquare.Permuted.ArithFrame.traceless
#print axioms ZilberPink.Fuchsian.SpinSquare.Permuted.ArithFrame.traceless
#check ZilberPink.Fuchsian.SpinSquare.Permuted.ArithFrame.pinned
#print axioms ZilberPink.Fuchsian.SpinSquare.Permuted.ArithFrame.pinned
#check ZilberPink.Fuchsian.SpinSquare.Permuted.ArithFrame.rank_nonzero
#print axioms ZilberPink.Fuchsian.SpinSquare.Permuted.ArithFrame.rank_nonzero
#check ZilberPink.Fuchsian.SpinSquare.Permuted.ArithFrame.neutral_frames
#print axioms ZilberPink.Fuchsian.SpinSquare.Permuted.ArithFrame.neutral_frames
#check ZilberPink.Fuchsian.SpinSquare.Permuted.ArithFrame.algebraic_of_drop
#print axioms ZilberPink.Fuchsian.SpinSquare.Permuted.ArithFrame.algebraic_of_drop
#check ZilberPink.Fuchsian.SpinSquare.Dimension.Frame.Matches.rank_eq
#print axioms ZilberPink.Fuchsian.SpinSquare.Dimension.Frame.Matches.rank_eq
#check ZilberPink.Fuchsian.SpinSquare.Dimension.delta_one_plus
#print axioms ZilberPink.Fuchsian.SpinSquare.Dimension.delta_one_plus
#check ZilberPink.Fuchsian.SpinSquare.Dimension.increment_one
#print axioms ZilberPink.Fuchsian.SpinSquare.Dimension.increment_one
#check ZilberPink.Fuchsian.SpinSquare.Dimension.size_eq_length
#print axioms ZilberPink.Fuchsian.SpinSquare.Dimension.size_eq_length
#check ZilberPink.Fuchsian.SpinSquare.Dimension.compare_size
#print axioms ZilberPink.Fuchsian.SpinSquare.Dimension.compare_size
#check ZilberPink.Fuchsian.SpinSquare.Dimension.Splits.rank_eq
#print axioms ZilberPink.Fuchsian.SpinSquare.Dimension.Splits.rank_eq
#check ZilberPink.Fuchsian.SpinSquare.Dimension.Splits.drop_iff
#print axioms ZilberPink.Fuchsian.SpinSquare.Dimension.Splits.drop_iff
#check ZilberPink.Fuchsian.SpinSquare.Dimension.Splits.compare
#print axioms ZilberPink.Fuchsian.SpinSquare.Dimension.Splits.compare
#check ZilberPink.Fuchsian.SpinSquare.Dimension.Splits.dimension_eq
#print axioms ZilberPink.Fuchsian.SpinSquare.Dimension.Splits.dimension_eq
#check ZilberPink.Fuchsian.SpinSquare.Dimension.Splits.centralizer_bound
#print axioms ZilberPink.Fuchsian.SpinSquare.Dimension.Splits.centralizer_bound
#check ZilberPink.Fuchsian.SpinSquare.Dimension.Splits.full_of_finrank
#print axioms ZilberPink.Fuchsian.SpinSquare.Dimension.Splits.full_of_finrank
#check ZilberPink.Fuchsian.SpinSquare.Dimension.moving_domain_eq
#print axioms ZilberPink.Fuchsian.SpinSquare.Dimension.moving_domain_eq
#check ZilberPink.Fuchsian.SpinSquare.Dimension.moving_drop_iff
#print axioms ZilberPink.Fuchsian.SpinSquare.Dimension.moving_drop_iff
#check ZilberPink.Fuchsian.SpinSquare.Permuted.supported_shape
#print axioms ZilberPink.Fuchsian.SpinSquare.Permuted.supported_shape
#check ZilberPink.Fuchsian.SpinSquare.Permuted.domain_eq_blocks
#print axioms ZilberPink.Fuchsian.SpinSquare.Permuted.domain_eq_blocks
#check ZilberPink.Fuchsian.SpinSquare.Permuted.drop_iff_of_blocks
#print axioms ZilberPink.Fuchsian.SpinSquare.Permuted.drop_iff_of_blocks
#check ZilberPink.Fuchsian.SpinSquare.Permuted.drop_of_ternary
#print axioms ZilberPink.Fuchsian.SpinSquare.Permuted.drop_of_ternary
#check ZilberPink.Fuchsian.SpinSquare.Dimension.TernaryIdeals.projections
#print axioms ZilberPink.Fuchsian.SpinSquare.Dimension.TernaryIdeals.projections
#check ZilberPink.Fuchsian.SpinSquare.Dimension.eq_zero_of_fixed_step
#print axioms ZilberPink.Fuchsian.SpinSquare.Dimension.eq_zero_of_fixed_step
#check ZilberPink.Fuchsian.SpinSquare.Dimension.shape_of_frame
#print axioms ZilberPink.Fuchsian.SpinSquare.Dimension.shape_of_frame
#check ZilberPink.Fuchsian.SpinSquare.Dimension.TernaryIdeals.local_splittings
#print axioms ZilberPink.Fuchsian.SpinSquare.Dimension.TernaryIdeals.local_splittings
#check ZilberPink.Fuchsian.SpinSquare.Dimension.TernaryIdeals.domain_eq
#print axioms ZilberPink.Fuchsian.SpinSquare.Dimension.TernaryIdeals.domain_eq
#check ZilberPink.Fuchsian.SpinSquare.Dimension.TernaryIdeals.of_equiv
#print axioms ZilberPink.Fuchsian.SpinSquare.Dimension.TernaryIdeals.of_equiv
#check ZilberPink.Fuchsian.SpinSquare.Dimension.TernaryIdeals.of_conjugate
#print axioms ZilberPink.Fuchsian.SpinSquare.Dimension.TernaryIdeals.of_conjugate
#check ZilberPink.Fuchsian.SpinSquare.Dimension.TernaryIdeals.iff_of_finite_index
#print axioms ZilberPink.Fuchsian.SpinSquare.Dimension.TernaryIdeals.iff_of_finite_index
#check ZilberPink.Fuchsian.SpinSquare.Dimension.TernaryIdeals.pullback_iff
#print axioms ZilberPink.Fuchsian.SpinSquare.Dimension.TernaryIdeals.pullback_iff
#check ZilberPink.Fuchsian.SpinSquare.Dimension.TernaryIdeals.exists_line_pullback
#print axioms ZilberPink.Fuchsian.SpinSquare.Dimension.TernaryIdeals.exists_line_pullback
#check ZilberPink.Coordinates.HorizontalExtension.near_step_eq_of_no_adjacent
#print axioms ZilberPink.Coordinates.HorizontalExtension.near_step_eq_of_no_adjacent
#check ZilberPink.Coordinates.Variation.FullMonodromyLie.pullback_of_finite_index
#print axioms ZilberPink.Coordinates.Variation.FullMonodromyLie.pullback_of_finite_index
#check ZilberPink.Coordinates.Variation.FullMonodromyLie.domain_of_finite_index
#print axioms ZilberPink.Coordinates.Variation.FullMonodromyLie.domain_of_finite_index
#check ZilberPink.Coordinates.ScalarIncidence.roots_near
#print axioms ZilberPink.Coordinates.ScalarIncidence.roots_near
#check ZilberPink.Coordinates.ScalarIncidence.projects_onto_open
#print axioms ZilberPink.Coordinates.ScalarIncidence.projects_onto_open
#check ZilberPink.Coordinates.ScalarIncidence.finite_cover
#print axioms ZilberPink.Coordinates.ScalarIncidence.finite_cover
#check ZilberPink.Coordinates.ScalarIncidence.isolated_on_specializations
#print axioms ZilberPink.Coordinates.ScalarIncidence.isolated_on_specializations
#check ZilberPink.Coordinates.ScalarIncidence.persists_of_polynomial
#print axioms ZilberPink.Coordinates.ScalarIncidence.persists_of_polynomial
#check ZilberPink.Coordinates.ScalarIncidence.finite_divisor_cover
#print axioms ZilberPink.Coordinates.ScalarIncidence.finite_divisor_cover
#check ZilberPink.Coordinates.ScalarIncidence.persists
#print axioms ZilberPink.Coordinates.ScalarIncidence.persists
#check ZilberPink.Coordinates.ScalarIncidence.rank_near
#print axioms ZilberPink.Coordinates.ScalarIncidence.rank_near
#check ZilberPink.Coordinates.ScalarIncidence.arithmetic_specials
#print axioms ZilberPink.Coordinates.ScalarIncidence.arithmetic_specials
#check ZilberPink.Coordinates.AffinePrincipal.exists_surjective_line
#print axioms ZilberPink.Coordinates.AffinePrincipal.exists_surjective_line
#check ZilberPink.Coordinates.AffinePrincipal.exists_surjective_special_line
#print axioms ZilberPink.Coordinates.AffinePrincipal.exists_surjective_special_line
#check ZilberPink.Coordinates.AffinePrincipal.arithmetic_special_divisor_of_loops
#print axioms ZilberPink.Coordinates.AffinePrincipal.arithmetic_special_divisor_of_loops
#check ZilberPink.Coordinates.AffinePrincipal.arithmetic_specials_of_loops
#print axioms ZilberPink.Coordinates.AffinePrincipal.arithmetic_specials_of_loops
#check ZilberPink.Fuchsian.SpinSquare.Dimension.highest_germ
#print axioms ZilberPink.Fuchsian.SpinSquare.Dimension.highest_germ
#check ZilberPink.Fuchsian.SpinSquare.Dimension.HighGerm.exists_equation
#print axioms ZilberPink.Fuchsian.SpinSquare.Dimension.HighGerm.exists_equation
#check ZilberPink.Fuchsian.SpinSquare.Dimension.detects_of_splittings
#print axioms ZilberPink.Fuchsian.SpinSquare.Dimension.detects_of_splittings
#check ZilberPink.Fuchsian.SpinSquare.Dimension.TernaryIdeals.detects
#print axioms ZilberPink.Fuchsian.SpinSquare.Dimension.TernaryIdeals.detects
#check ZilberPink.Fuchsian.SpinSquare.Dimension.TernaryIdeals.moving_of_loops
#print axioms ZilberPink.Fuchsian.SpinSquare.Dimension.TernaryIdeals.moving_of_loops
#check ZilberPink.Fuchsian.SpinSquare.Dimension.TernaryIdeals.moving_of_source_loops
#print axioms ZilberPink.Fuchsian.SpinSquare.Dimension.TernaryIdeals.moving_of_source_loops
#check ZilberPink.Fuchsian.SpinSquare.Dimension.TernaryIdeals.arithmetic_of_loops
#print axioms ZilberPink.Fuchsian.SpinSquare.Dimension.TernaryIdeals.arithmetic_of_loops
#check ZilberPink.Legendre.DisjointCusp.finite_curve_of_nonarithmetic_triples
#print axioms ZilberPink.Legendre.DisjointCusp.finite_curve_of_nonarithmetic_triples
#check ZilberPink.Legendre.DisjointCusp.GeometricTriples.zilberPink
#print axioms ZilberPink.Legendre.DisjointCusp.GeometricTriples.zilberPink
#check ZilberPink.Legendre.DisjointCusp.GeometricTriples.system
#print axioms ZilberPink.Legendre.DisjointCusp.GeometricTriples.system
#check ZilberPink.Legendre.HeckeDivisor.finite_without_contraction
#print axioms ZilberPink.Legendre.HeckeDivisor.finite_without_contraction
#check ZilberPink.Legendre.HeckeDivisor.finite_retaining
#print axioms ZilberPink.Legendre.HeckeDivisor.finite_retaining
#check ZilberPink.Legendre.HeckeDivisor.finite_of_nonarithmetic_triples
#print axioms ZilberPink.Legendre.HeckeDivisor.finite_of_nonarithmetic_triples
#check ZilberPink.Legendre.HeckeDivisor.ordinaryDivisors_iff_arithmetic
#print axioms ZilberPink.Legendre.HeckeDivisor.ordinaryDivisors_iff_arithmetic
#check ZilberPink.Coordinates.CodimensionTest.inputs_iff_finite
#print axioms ZilberPink.Coordinates.CodimensionTest.inputs_iff_finite
#check ZilberPink.Coordinates.CodimensionTest.relative_fiber
#print axioms ZilberPink.Coordinates.CodimensionTest.relative_fiber
#check ZilberPink.Coordinates.CodimensionTest.period_optima_subset
#print axioms ZilberPink.Coordinates.CodimensionTest.period_optima_subset
#check ZilberPink.Coordinates.CodimensionTest.inputs_iff_finitePeriod
#print axioms ZilberPink.Coordinates.CodimensionTest.inputs_iff_finitePeriod
#check ZilberPink.Coordinates.CodimensionTest.inputs_iff_periodInputs
#print axioms ZilberPink.Coordinates.CodimensionTest.inputs_iff_periodInputs
#check ZilberPink.Coordinates.CodimensionTest.inputs_iff_periodUnion
#print axioms ZilberPink.Coordinates.CodimensionTest.inputs_iff_periodUnion
#check ZilberPink.Coordinates.CodimensionTest.test_iff
#print axioms ZilberPink.Coordinates.CodimensionTest.test_iff
#check ZilberPink.Coordinates.CodimensionTest.arithmetic_optima
#print axioms ZilberPink.Coordinates.CodimensionTest.arithmetic_optima
#check ZilberPink.Coordinates.CodimensionTest.inputs_iff_arithmetic
#print axioms ZilberPink.Coordinates.CodimensionTest.inputs_iff_arithmetic
#check ZilberPink.Legendre.HeckeDivisor.pointDivisors_iff_arithmetic
#print axioms ZilberPink.Legendre.HeckeDivisor.pointDivisors_iff_arithmetic
#check ZilberPink.Legendre.HeckeDivisor.periodUnion_without_contraction
#print axioms ZilberPink.Legendre.HeckeDivisor.periodUnion_without_contraction
#check ZilberPink.Legendre.HeckeDivisor.pointPeriodUnion_iff_arithmetic
#print axioms ZilberPink.Legendre.HeckeDivisor.pointPeriodUnion_iff_arithmetic
#check ZilberPink.Legendre.HeckeDivisor.independent_projection
#print axioms ZilberPink.Legendre.HeckeDivisor.independent_projection
#check ZilberPink.Legendre.HeckeDivisor.pointEllipticThrough_steps_iff
#print axioms ZilberPink.Legendre.HeckeDivisor.pointEllipticThrough_steps_iff
#check ZilberPink.Legendre.HeckeDivisor.pointEllipticThrough_two_iff
#print axioms ZilberPink.Legendre.HeckeDivisor.pointEllipticThrough_two_iff
#check ZilberPink.Coordinates.SpinProduct.external_ternary
#print axioms ZilberPink.Coordinates.SpinProduct.external_ternary
#check ZilberPink.Coordinates.SpinProduct.FullTernary.external
#print axioms ZilberPink.Coordinates.SpinProduct.FullTernary.external
#check ZilberPink.Coordinates.SpinProduct.arithmetic_external
#print axioms ZilberPink.Coordinates.SpinProduct.arithmetic_external
#check ZilberPink.Coordinates.SpinProduct.principal_pair
#print axioms ZilberPink.Coordinates.SpinProduct.principal_pair
#check ZilberPink.Coordinates.SpinProduct.pullbacks_specials
#print axioms ZilberPink.Coordinates.SpinProduct.pullbacks_specials
#check ZilberPink.Coordinates.SpinProduct.principal_list
#print axioms ZilberPink.Coordinates.SpinProduct.principal_list
#check ZilberPink.Coordinates.SpinProduct.principal_square
#print axioms ZilberPink.Coordinates.SpinProduct.principal_square
#check ZilberPink.Coordinates.SpinProduct.principal_powers
#print axioms ZilberPink.Coordinates.SpinProduct.principal_powers
#check ZilberPink.Coordinates.SpinProduct.full_moving
#print axioms ZilberPink.Coordinates.SpinProduct.full_moving
#check ZilberPink.Coordinates.SpinProduct.HasTernaryIdeals.of_period_zero
#print axioms ZilberPink.Coordinates.SpinProduct.HasTernaryIdeals.of_period_zero
#check ZilberPink.Coordinates.SpinProduct.principal_moving
#print axioms ZilberPink.Coordinates.SpinProduct.principal_moving
#check ZilberPink.Coordinates.SpinProduct.principal_represented_full
#print axioms ZilberPink.Coordinates.SpinProduct.principal_represented_full
#check ZilberPink.Coordinates.SpinProduct.principal_represented_filling
#print axioms ZilberPink.Coordinates.SpinProduct.principal_represented_filling
#check ZilberPink.Coordinates.GradingProjector.projectLie_trace
#print axioms ZilberPink.Coordinates.GradingProjector.projectLie_trace
#check ZilberPink.Coordinates.GradingProjector.projectLie_selfAdjoint
#print axioms ZilberPink.Coordinates.GradingProjector.projectLie_selfAdjoint
#check ZilberPink.Coordinates.GradingProjector.commute_ad_of_normalizer
#print axioms ZilberPink.Coordinates.GradingProjector.commute_ad_of_normalizer
#check ZilberPink.Fuchsian.SpinSquare.Sample.discrepancy_end
#print axioms ZilberPink.Fuchsian.SpinSquare.Sample.discrepancy_end
#check ZilberPink.Fuchsian.SpinSquare.Sample.endomorphisms
#print axioms ZilberPink.Fuchsian.SpinSquare.Sample.endomorphisms
#check ZilberPink.Fuchsian.SpinSquare.Sample.real_persists
#print axioms ZilberPink.Fuchsian.SpinSquare.Sample.real_persists
#check ZilberPink.Fuchsian.SpinSquare.Sample.rank_of_normalizes
#print axioms ZilberPink.Fuchsian.SpinSquare.Sample.rank_of_normalizes
#check ZilberPink.Fuchsian.SpinSquare.Sample.not_special_of_normalizes
#print axioms ZilberPink.Fuchsian.SpinSquare.Sample.not_special_of_normalizes
#check ZilberPink.Fuchsian.SpinSquare.Sample.not_special_of_mem_lie
#print axioms ZilberPink.Fuchsian.SpinSquare.Sample.not_special_of_mem_lie
#check ZilberPink.Fuchsian.SpinSquare.Sample.hodgeAlong_of_normalizes
#print axioms ZilberPink.Fuchsian.SpinSquare.Sample.hodgeAlong_of_normalizes
#check ZilberPink.Fuchsian.SpinSquare.LieTest.not_special
#print axioms ZilberPink.Fuchsian.SpinSquare.LieTest.not_special
#check ZilberPink.Fuchsian.SpinSquare.LieTest.arithmetic_specials
#print axioms ZilberPink.Fuchsian.SpinSquare.LieTest.arithmetic_specials
#check ZilberPink.Fuchsian.SpinSquare.LieTest.velocity_iff
#print axioms ZilberPink.Fuchsian.SpinSquare.LieTest.velocity_iff
#check ZilberPink.Fuchsian.SpinSquare.LieTest.integer_obstruction
#print axioms ZilberPink.Fuchsian.SpinSquare.LieTest.integer_obstruction
#check ZilberPink.Fuchsian.SpinSquare.Permuted.ArithFrame.raw_in_point_of_max
#print axioms ZilberPink.Fuchsian.SpinSquare.Permuted.ArithFrame.raw_in_point_of_max
#check ZilberPink.Fuchsian.SpinSquare.Permuted.ArithFrame.maximal_iff_in_point
#print axioms ZilberPink.Fuchsian.SpinSquare.Permuted.ArithFrame.maximal_iff_in_point
#check ZilberPink.Fuchsian.SpinSquare.Permuted.ArithFrame.not_special_iff_normalizes
#print axioms ZilberPink.Fuchsian.SpinSquare.Permuted.ArithFrame.not_special_iff_normalizes
#check ZilberPink.Fuchsian.SpinSquare.Permuted.ArithFrame.arithmetic_iff_normalizes
#print axioms ZilberPink.Fuchsian.SpinSquare.Permuted.ArithFrame.arithmetic_iff_normalizes
#check ZilberPink.Fuchsian.SpinSquare.Permuted.ArithFrame.special_iff_obstruction
#print axioms ZilberPink.Fuchsian.SpinSquare.Permuted.ArithFrame.special_iff_obstruction
#check ZilberPink.Fuchsian.SpinSquare.Dimension.Frame.ellipticLift
#print axioms ZilberPink.Fuchsian.SpinSquare.Dimension.Frame.ellipticLift
#check ZilberPink.Fuchsian.SpinSquare.Dimension.EllipticLift.representation_end
#print axioms ZilberPink.Fuchsian.SpinSquare.Dimension.EllipticLift.representation_end
#check ZilberPink.Fuchsian.SpinSquare.Dimension.Splits.exists_elliptic
#print axioms ZilberPink.Fuchsian.SpinSquare.Dimension.Splits.exists_elliptic
#check ZilberPink.Fuchsian.SpinSquare.Dimension.Splits.preserves_elliptic
#print axioms ZilberPink.Fuchsian.SpinSquare.Dimension.Splits.preserves_elliptic
#check ZilberPink.Fuchsian.SpinSquare.Dimension.Splits.exists_elliptic_ranked
#print axioms ZilberPink.Fuchsian.SpinSquare.Dimension.Splits.exists_elliptic_ranked
#check ZilberPink.Fuchsian.SpinSquare.Dimension.Splits.exists_elliptic_compressed
#print axioms ZilberPink.Fuchsian.SpinSquare.Dimension.Splits.exists_elliptic_compressed
#print ZilberPink.Legendre.DisjointCusp.ArithmeticPairs
#print ZilberPink.Legendre.DisjointCusp.ArithmeticTriples
#check ZilberPink.Fuchsian.SpinSquare.PointField.specials_pair
#print axioms ZilberPink.Fuchsian.SpinSquare.PointField.specials_pair
#check ZilberPink.Fuchsian.SpinSquare.PointField.algebraic_sum
#print axioms ZilberPink.Fuchsian.SpinSquare.PointField.algebraic_sum
#check ZilberPink.Fuchsian.SpinSquare.PointField.matching_of_drop
#print axioms ZilberPink.Fuchsian.SpinSquare.PointField.matching_of_drop
#check ZilberPink.Fuchsian.SpinSquare.PointField.tangent_match
#print axioms ZilberPink.Fuchsian.SpinSquare.PointField.tangent_match
#check ZilberPink.Fuchsian.SpinSquare.PointField.parameter_algebraic
#print axioms ZilberPink.Fuchsian.SpinSquare.PointField.parameter_algebraic
#check ZilberPink.Fuchsian.SpinSquare.PointField.algebraic_curve
#print axioms ZilberPink.Fuchsian.SpinSquare.PointField.algebraic_curve
#check ZilberPink.Fuchsian.SpinSquare.PointField.diagonal_of_transcendental
#print axioms ZilberPink.Fuchsian.SpinSquare.PointField.diagonal_of_transcendental
#check ZilberPink.Fuchsian.SpinSquare.PointField.match_near
#print axioms ZilberPink.Fuchsian.SpinSquare.PointField.match_near
#check ZilberPink.Coordinates.Variation.monodromyDimension_ge_three
#print axioms ZilberPink.Coordinates.Variation.monodromyDimension_ge_three
#check ZilberPink.Coordinates.Variation.pointOrbitRank_tateShift
#print axioms ZilberPink.Coordinates.Variation.pointOrbitRank_tateShift
#check ZilberPink.Coordinates.Variation.special_point_iff_orbit_drop_curve
#print axioms ZilberPink.Coordinates.Variation.special_point_iff_orbit_drop_curve
#check ZilberPink.Fuchsian.SpinSquare.Joint.op_bracket
#print axioms ZilberPink.Fuchsian.SpinSquare.Joint.op_bracket
#check ZilberPink.Fuchsian.SpinSquare.Joint.lie_range
#print axioms ZilberPink.Fuchsian.SpinSquare.Joint.lie_range
#check ZilberPink.Fuchsian.SpinSquare.Joint.axis_zero
#print axioms ZilberPink.Fuchsian.SpinSquare.Joint.axis_zero
#check ZilberPink.Fuchsian.SpinSquare.Joint.Graph.intertwines
#print axioms ZilberPink.Fuchsian.SpinSquare.Joint.Graph.intertwines
#check ZilberPink.Fuchsian.SpinSquare.Joint.congruence
#print axioms ZilberPink.Fuchsian.SpinSquare.Joint.congruence
#check ZilberPink.Fuchsian.SpinSquare.Joint.exists_similitude
#print axioms ZilberPink.Fuchsian.SpinSquare.Joint.exists_similitude
#check ZilberPink.Fuchsian.SpinSquare.Joint.rank_one_iff
#print axioms ZilberPink.Fuchsian.SpinSquare.Joint.rank_one_iff
#check ZilberPink.Fuchsian.SpinSquare.Joint.rank_two_iff
#print axioms ZilberPink.Fuchsian.SpinSquare.Joint.rank_two_iff
#check ZilberPink.Fuchsian.SpinSquare.Joint.rank_one_iff_isom
#print axioms ZilberPink.Fuchsian.SpinSquare.Joint.rank_one_iff_isom
#check ZilberPink.Fuchsian.SpinSquare.Joint.rank_one_iff_ray
#print axioms ZilberPink.Fuchsian.SpinSquare.Joint.rank_one_iff_ray
#check ZilberPink.Fuchsian.SpinSquare.Joint.isometry_iff
#print axioms ZilberPink.Fuchsian.SpinSquare.Joint.isometry_iff
#check ZilberPink.Fuchsian.SpinSquare.Cross.Similarity.torus
#print axioms ZilberPink.Fuchsian.SpinSquare.Cross.Similarity.torus
#check ZilberPink.Fuchsian.SpinSquare.Cross.pair_germ
#print axioms ZilberPink.Fuchsian.SpinSquare.Cross.pair_germ
#check ZilberPink.Fuchsian.SpinSquare.Cross.exists_match
#print axioms ZilberPink.Fuchsian.SpinSquare.Cross.exists_match
#check ZilberPink.Fuchsian.SpinSquare.Cross.equation_of_match
#print axioms ZilberPink.Fuchsian.SpinSquare.Cross.equation_of_match
#check ZilberPink.Fuchsian.SpinSquare.Cross.comparison_agrees
#print axioms ZilberPink.Fuchsian.SpinSquare.Cross.comparison_agrees
#check ZilberPink.Fuchsian.SpinSquare.Cross.comparison_constant
#print axioms ZilberPink.Fuchsian.SpinSquare.Cross.comparison_constant
#check ZilberPink.Fuchsian.SpinSquare.Cross.scalar_on_branch
#print axioms ZilberPink.Fuchsian.SpinSquare.Cross.scalar_on_branch
#check ZilberPink.Fuchsian.SpinSquare.Cross.discrepancy_scalar
#print axioms ZilberPink.Fuchsian.SpinSquare.Cross.discrepancy_scalar
#check ZilberPink.Fuchsian.SpinSquare.Cross.discrepancy_clean
#print axioms ZilberPink.Fuchsian.SpinSquare.Cross.discrepancy_clean
#check ZilberPink.Coordinates.AffinePrincipal.radial_open
#print axioms ZilberPink.Coordinates.AffinePrincipal.radial_open
#check ZilberPink.Coordinates.AffinePrincipal.exists_algebraic_chord
#print axioms ZilberPink.Coordinates.AffinePrincipal.exists_algebraic_chord
#check ZilberPink.Coordinates.AffinePrincipal.exists_algebraic_line
#print axioms ZilberPink.Coordinates.AffinePrincipal.exists_algebraic_line
#check ZilberPink.Coordinates.Variation.exists_closed_of_special_drop
#print axioms ZilberPink.Coordinates.Variation.exists_closed_of_special_drop
#check ZilberPink.Coordinates.Variation.exists_period_obstacles
#print axioms ZilberPink.Coordinates.Variation.exists_period_obstacles
#check ZilberPink.Coordinates.AffinePrincipal.exists_special_line
#print axioms ZilberPink.Coordinates.AffinePrincipal.exists_special_line
#check ZilberPink.Coordinates.AffinePrincipal.arithmetic_special_divisor
#print axioms ZilberPink.Coordinates.AffinePrincipal.arithmetic_special_divisor
#check ZilberPink.Coordinates.AffinePrincipal.arithmetic_specials_low_rank
#print axioms ZilberPink.Coordinates.AffinePrincipal.arithmetic_specials_low_rank
#check ZilberPink.Coordinates.SpinSweep.pair_of_divisors
#print axioms ZilberPink.Coordinates.SpinSweep.pair_of_divisors
#check ZilberPink.Coordinates.SpinSweep.Preserves.full_drop_le
#print axioms ZilberPink.Coordinates.SpinSweep.Preserves.full_drop_le
#check ZilberPink.Coordinates.SpinSweep.ternary_of_low_rank
#print axioms ZilberPink.Coordinates.SpinSweep.ternary_of_low_rank
#check ZilberPink.Coordinates.SpinSweep.separate
#print axioms ZilberPink.Coordinates.SpinSweep.separate
#check ZilberPink.Coordinates.SpinSweep.TernaryPairs.full_specials
#print axioms ZilberPink.Coordinates.SpinSweep.TernaryPairs.full_specials
#check ZilberPink.Coordinates.SpinSweep.TernaryPairs.moving_specials
#print axioms ZilberPink.Coordinates.SpinSweep.TernaryPairs.moving_specials
#check ZilberPink.Coordinates.SpinSweep.TernaryPairs.filling_specials
#print axioms ZilberPink.Coordinates.SpinSweep.TernaryPairs.filling_specials
#check ZilberPink.Coordinates.SpinSweep.principal_of_lines
#print axioms ZilberPink.Coordinates.SpinSweep.principal_of_lines
#check ZilberPink.Coordinates.SpinSweep.line
#print axioms ZilberPink.Coordinates.SpinSweep.line
#check ZilberPink.Coordinates.SpinSweep.principal
#print axioms ZilberPink.Coordinates.SpinSweep.principal
#check ZilberPink.Coordinates.SpinSweep.principal_specials
#print axioms ZilberPink.Coordinates.SpinSweep.principal_specials
#check ZilberPink.Coordinates.SpinSweep.principal_represented_specials
#print axioms ZilberPink.Coordinates.SpinSweep.principal_represented_specials
#check ZilberPink.Coordinates.SpinSweep.principal_moving_specials
#print axioms ZilberPink.Coordinates.SpinSweep.principal_moving_specials
#check ZilberPink.Coordinates.SpinSweep.principal_full_specials
#print axioms ZilberPink.Coordinates.SpinSweep.principal_full_specials
#check ZilberPink.Coordinates.SpinSweep.principal_full_excess
#print axioms ZilberPink.Coordinates.SpinSweep.principal_full_excess
#check ZilberPink.Coordinates.SpinSweep.principal_full_drops
#print axioms ZilberPink.Coordinates.SpinSweep.principal_full_drops
#check ZilberPink.Coordinates.SpinSweep.product
#print axioms ZilberPink.Coordinates.SpinSweep.product
#check ZilberPink.Coordinates.SpinSweep.pullbacks_specials
#print axioms ZilberPink.Coordinates.SpinSweep.pullbacks_specials
#check ZilberPink.Coordinates.SpinSweep.principal_square
#print axioms ZilberPink.Coordinates.SpinSweep.principal_square
#check ZilberPink.Coordinates.SpinSweep.principal_powers
#print axioms ZilberPink.Coordinates.SpinSweep.principal_powers
#check ZilberPink.Legendre.HeckeDrive.dense
#print axioms ZilberPink.Legendre.HeckeDrive.dense
#check ZilberPink.Legendre.HeckeNull.Driven.rigid
#print axioms ZilberPink.Legendre.HeckeNull.Driven.rigid
#check ZilberPink.Legendre.HeckeLift.exists_modular_roots
#print axioms ZilberPink.Legendre.HeckeLift.exists_modular_roots
#check ZilberPink.Legendre.HeckeSurface.finite_varying
#print axioms ZilberPink.Legendre.HeckeSurface.finite_varying
#check ZilberPink.Legendre.HeckeSurface.finite_curves
#print axioms ZilberPink.Legendre.HeckeSurface.finite_curves
#check ZilberPink.Legendre.DisjointCusp.finite_transcendental_pairs
#print axioms ZilberPink.Legendre.DisjointCusp.finite_transcendental_pairs
#check ZilberPink.Legendre.DisjointCusp.finite_pairs_nonarithmetic
#print axioms ZilberPink.Legendre.DisjointCusp.finite_pairs_nonarithmetic
#check ZilberPink.Legendre.DisjointCusp.remainingPairs_iff_arithmetic
#print axioms ZilberPink.Legendre.DisjointCusp.remainingPairs_iff_arithmetic
#check ZilberPink.Legendre.DisjointCusp.curveFiniteness_iff_arithmetic
#print axioms ZilberPink.Legendre.DisjointCusp.curveFiniteness_iff_arithmetic
#check ZilberPink.Legendre.DisjointCusp.pointEllipticThrough_one_iff_arithmetic
#print axioms ZilberPink.Legendre.DisjointCusp.pointEllipticThrough_one_iff_arithmetic
#print ZilberPink.Fuchsian.SpinSquare.Permuted.Defined
#print ZilberPink.Fuchsian.SpinSquare.Permuted.Supported
#print ZilberPink.Fuchsian.SpinSquare.Permuted.TernaryIdeals
#print ZilberPink.Fuchsian.SpinSquare.Permuted.Residual
#print ZilberPink.Fuchsian.SpinSquare.Permuted.Multiplier
#print ZilberPink.Fuchsian.SpinSquare.Permuted.Centroid
#print ZilberPink.Fuchsian.SpinSquare.Permuted.bracketColumn
#print ZilberPink.Fuchsian.SpinSquare.Permuted.LinearTest
#print ZilberPink.Fuchsian.SpinSquare.PointField.Good
#print ZilberPink.ScottMotion.RealSites.residualList
#print ZilberPink.ScottMotion.RealSites.ResidualCertificates
#print ZilberPink.ScottMotion.RealSites.residualCodes
#print ZilberPink.ScottMotion.RealSites.PoleData.ResidualCertificates
#print ZilberPink.Coordinates.ShortPower.Test
#print ZilberPink.Coordinates.RationalAdvance.ClearsAtMax
#print ZilberPink.Coordinates.RationalAdvance.lieDenominator
#print ZilberPink.Coordinates.RationalAdvance.PointDenominatorBits
#print ZilberPink.Coordinates.RationalAdvance.DenominatorWitnesses
#check ZilberPink.Fuchsian.SpinSquare.PointField.specials_low_rank
#print axioms ZilberPink.Fuchsian.SpinSquare.PointField.specials_low_rank
#check ZilberPink.Fuchsian.SpinSquare.PointField.moving_specials
#print axioms ZilberPink.Fuchsian.SpinSquare.PointField.moving_specials
#check ZilberPink.Fuchsian.SpinSquare.PointField.specials_filling
#print axioms ZilberPink.Fuchsian.SpinSquare.PointField.specials_filling
#check ZilberPink.Fuchsian.SpinSquare.PointField.algebraic_of_drop
#print axioms ZilberPink.Fuchsian.SpinSquare.PointField.algebraic_of_drop
#check ZilberPink.Fuchsian.SpinSquare.PointField.arithmetic_specials
#print axioms ZilberPink.Fuchsian.SpinSquare.PointField.arithmetic_specials
#check ZilberPink.Fuchsian.SpinSquare.PointField.Good.algebraic
#print axioms ZilberPink.Fuchsian.SpinSquare.PointField.Good.algebraic
#check ZilberPink.Fuchsian.SpinSquare.PointField.Good.tangent
#print axioms ZilberPink.Fuchsian.SpinSquare.PointField.Good.tangent
#check ZilberPink.Fuchsian.SpinSquare.PointField.exists_good
#print axioms ZilberPink.Fuchsian.SpinSquare.PointField.exists_good
#check ZilberPink.Fuchsian.SpinSquare.PointField.active_transcendental
#print axioms ZilberPink.Fuchsian.SpinSquare.PointField.active_transcendental
#check ZilberPink.Fuchsian.SpinSquare.PointField.stationary_iff
#print axioms ZilberPink.Fuchsian.SpinSquare.PointField.stationary_iff
#check ZilberPink.Fuchsian.SpinSquare.PointField.arithmetic_zero
#print axioms ZilberPink.Fuchsian.SpinSquare.PointField.arithmetic_zero
#check ZilberPink.Fuchsian.SpinSquare.PointField.horizontal_correction
#print axioms ZilberPink.Fuchsian.SpinSquare.PointField.horizontal_correction
#check ZilberPink.Fuchsian.SpinSquare.PointField.horizontal_hodge
#print axioms ZilberPink.Fuchsian.SpinSquare.PointField.horizontal_hodge
#check ZilberPink.Fuchsian.SpinSquare.PointField.derivative_eigen
#print axioms ZilberPink.Fuchsian.SpinSquare.PointField.derivative_eigen
#check ZilberPink.Fuchsian.SpinSquare.PointField.neutral_eigen
#print axioms ZilberPink.Fuchsian.SpinSquare.PointField.neutral_eigen
#check ZilberPink.Fuchsian.SpinSquare.PointField.velocity_high
#print axioms ZilberPink.Fuchsian.SpinSquare.PointField.velocity_high
#check ZilberPink.Fuchsian.SpinSquare.PointField.glue
#print axioms ZilberPink.Fuchsian.SpinSquare.PointField.glue
#check ZilberPink.Fuchsian.SpinSquare.PointField.extend_solution
#print axioms ZilberPink.Fuchsian.SpinSquare.PointField.extend_solution
#check ZilberPink.Fuchsian.SpinSquare.PointField.arithmetic_velocity
#print axioms ZilberPink.Fuchsian.SpinSquare.PointField.arithmetic_velocity
#check ZilberPink.Fuchsian.SpinSquare.Permuted.atom_real
#print axioms ZilberPink.Fuchsian.SpinSquare.Permuted.atom_real
#check ZilberPink.Fuchsian.SpinSquare.Permuted.atom_three
#print axioms ZilberPink.Fuchsian.SpinSquare.Permuted.atom_three
#check ZilberPink.Fuchsian.SpinSquare.Permuted.compl_atom
#print axioms ZilberPink.Fuchsian.SpinSquare.Permuted.compl_atom
#check ZilberPink.Fuchsian.SpinSquare.Permuted.compl_defined
#print axioms ZilberPink.Fuchsian.SpinSquare.Permuted.compl_defined
#check ZilberPink.Fuchsian.SpinSquare.Permuted.exists_supported_of_finrank
#print axioms ZilberPink.Fuchsian.SpinSquare.Permuted.exists_supported_of_finrank
#check ZilberPink.Fuchsian.SpinSquare.Permuted.transition_bracket
#print axioms ZilberPink.Fuchsian.SpinSquare.Permuted.transition_bracket
#check ZilberPink.Fuchsian.SpinSquare.Permuted.Supported.identifies
#print axioms ZilberPink.Fuchsian.SpinSquare.Permuted.Supported.identifies
#check ZilberPink.Fuchsian.SpinSquare.Permuted.takes_pair
#print axioms ZilberPink.Fuchsian.SpinSquare.Permuted.takes_pair
#check ZilberPink.Fuchsian.SpinSquare.Permuted.Signs.scale
#print axioms ZilberPink.Fuchsian.SpinSquare.Permuted.Signs.scale
#check ZilberPink.Fuchsian.SpinSquare.Permuted.Signs.bracket_change
#print axioms ZilberPink.Fuchsian.SpinSquare.Permuted.Signs.bracket_change
#check ZilberPink.Fuchsian.SpinSquare.Permuted.Centroid.scalar_on_atom
#print axioms ZilberPink.Fuchsian.SpinSquare.Permuted.Centroid.scalar_on_atom
#check ZilberPink.Fuchsian.SpinSquare.Permuted.Multiplier.no_eigen
#print axioms ZilberPink.Fuchsian.SpinSquare.Permuted.Multiplier.no_eigen
#check ZilberPink.Fuchsian.SpinSquare.Permuted.no_multiplier_iff
#print axioms ZilberPink.Fuchsian.SpinSquare.Permuted.no_multiplier_iff
#check ZilberPink.Fuchsian.SpinSquare.Permuted.Separator.root_iff
#print axioms ZilberPink.Fuchsian.SpinSquare.Permuted.Separator.root_iff
#check ZilberPink.Fuchsian.SpinSquare.Permuted.centroid_columns
#print axioms ZilberPink.Fuchsian.SpinSquare.Permuted.centroid_columns
#check ZilberPink.Fuchsian.SpinSquare.Permuted.exists_linearTest
#print axioms ZilberPink.Fuchsian.SpinSquare.Permuted.exists_linearTest
#check ZilberPink.Fuchsian.SpinSquare.Permuted.LinearTest.split
#print axioms ZilberPink.Fuchsian.SpinSquare.Permuted.LinearTest.split
#check ZilberPink.Fuchsian.SpinSquare.Permuted.LinearTest.spectra
#print axioms ZilberPink.Fuchsian.SpinSquare.Permuted.LinearTest.spectra
#check ZilberPink.Coordinates.Variation.fullMonodromyLie_three
#print axioms ZilberPink.Coordinates.Variation.fullMonodromyLie_three
#check ZilberPink.Coordinates.Variation.monodromyDimension_three_any_weight
#print axioms ZilberPink.Coordinates.Variation.monodromyDimension_three_any_weight
#check ZilberPink.Coordinates.Variation.special_three_iff_shift_zero
#print axioms ZilberPink.Coordinates.Variation.special_three_iff_shift_zero
#check ZilberPink.Coordinates.Variation.domain_one_three
#print axioms ZilberPink.Coordinates.Variation.domain_one_three
#check ZilberPink.Coordinates.Variation.drop_three_iff
#print axioms ZilberPink.Coordinates.Variation.drop_three_iff
#check ZilberPink.Coordinates.Variation.domain_tateShift
#print axioms ZilberPink.Coordinates.Variation.domain_tateShift
#check ZilberPink.Coordinates.ShortPower.Test.pullbacks
#print axioms ZilberPink.Coordinates.ShortPower.Test.pullbacks
#check ZilberPink.Coordinates.ShortPower.finite_of_matches
#print axioms ZilberPink.Coordinates.ShortPower.finite_of_matches
#check ZilberPink.Coordinates.ShortPower.test_iff
#print axioms ZilberPink.Coordinates.ShortPower.test_iff
#check ZilberPink.Legendre.Factors.pointEllipticThrough_iff
#print axioms ZilberPink.Legendre.Factors.pointEllipticThrough_iff
#check ZilberPink.Legendre.Factors.pointEllipticThrough_one_iff
#print axioms ZilberPink.Legendre.Factors.pointEllipticThrough_one_iff
#check ZilberPink.Legendre.Factors.PointEllipticThrough.finite_input
#print axioms ZilberPink.Legendre.Factors.PointEllipticThrough.finite_input
#check ZilberPink.Coordinates.PairLoss.subadditive
#print axioms ZilberPink.Coordinates.PairLoss.subadditive
#check ZilberPink.Coordinates.PairLoss.select_drop
#print axioms ZilberPink.Coordinates.PairLoss.select_drop
#check ZilberPink.Coordinates.PairLoss.curve_iff
#print axioms ZilberPink.Coordinates.PairLoss.curve_iff
#check ZilberPink.Coordinates.PairLoss.arithmeticCompetitors_iff
#print axioms ZilberPink.Coordinates.PairLoss.arithmeticCompetitors_iff
#check ZilberPink.Coordinates.PairLoss.finiteOptima_iff_period
#print axioms ZilberPink.Coordinates.PairLoss.finiteOptima_iff_period
#check ZilberPink.Coordinates.PairLoss.finiteOptima_iff_relative_drops
#print axioms ZilberPink.Coordinates.PairLoss.finiteOptima_iff_relative_drops
#check ZilberPink.Coordinates.RationalAdvance.gram_clears
#print axioms ZilberPink.Coordinates.RationalAdvance.gram_clears
#check ZilberPink.Coordinates.RationalAdvance.gram_bound
#print axioms ZilberPink.Coordinates.RationalAdvance.gram_bound
#check ZilberPink.Coordinates.RationalAdvance.denominator_of_span
#print axioms ZilberPink.Coordinates.RationalAdvance.denominator_of_span
#check ZilberPink.Coordinates.RationalAdvance.least_at_max
#print axioms ZilberPink.Coordinates.RationalAdvance.least_at_max
#check ZilberPink.Coordinates.RationalAdvance.exact_certificate
#print axioms ZilberPink.Coordinates.RationalAdvance.exact_certificate
#check ZilberPink.Coordinates.RationalAdvance.column_bound
#print axioms ZilberPink.Coordinates.RationalAdvance.column_bound
#check ZilberPink.Coordinates.RationalAdvance.denominator_of_sample
#print axioms ZilberPink.Coordinates.RationalAdvance.denominator_of_sample
#check ZilberPink.Coordinates.RationalAdvance.height_of_sample
#print axioms ZilberPink.Coordinates.RationalAdvance.height_of_sample
#check ZilberPink.Coordinates.RationalAdvance.denominator_on_compact
#print axioms ZilberPink.Coordinates.RationalAdvance.denominator_on_compact
#check ZilberPink.Coordinates.RationalAdvance.height_on_compact
#print axioms ZilberPink.Coordinates.RationalAdvance.height_on_compact
#check ZilberPink.Coordinates.RationalAdvance.exists_marked_sample
#print axioms ZilberPink.Coordinates.RationalAdvance.exists_marked_sample
#check ZilberPink.Coordinates.RationalAdvance.denominator_of_site
#print axioms ZilberPink.Coordinates.RationalAdvance.denominator_of_site
#check ZilberPink.Coordinates.RationalAdvance.height_of_site
#print axioms ZilberPink.Coordinates.RationalAdvance.height_of_site
#check ZilberPink.Coordinates.RationalAdvance.subpower_iff
#print axioms ZilberPink.Coordinates.RationalAdvance.subpower_iff
#check ZilberPink.Coordinates.RationalAdvance.fixed_marking_iff
#print axioms ZilberPink.Coordinates.RationalAdvance.fixed_marking_iff
#check ZilberPink.Coordinates.RationalAdvance.heightComparison_iff
#print axioms ZilberPink.Coordinates.RationalAdvance.heightComparison_iff
#check ZilberPink.Coordinates.RationalAdvance.optimalHeightBound_iff
#print axioms ZilberPink.Coordinates.RationalAdvance.optimalHeightBound_iff
#check ZilberPink.Coordinates.RationalAdvance.witnesses_iff
#print axioms ZilberPink.Coordinates.RationalAdvance.witnesses_iff
#check ZilberPink.Coordinates.RationalAdvance.markedPointBits_iff
#print axioms ZilberPink.Coordinates.RationalAdvance.markedPointBits_iff
#check ZilberPink.Coordinates.RationalAdvance.finite_descent
#print axioms ZilberPink.Coordinates.RationalAdvance.finite_descent
#check ZilberPink.Fuchsian.SpinSquare.Permuted.pair_germ
#print axioms ZilberPink.Fuchsian.SpinSquare.Permuted.pair_germ
#check ZilberPink.Fuchsian.SpinSquare.Permuted.not_max
#print axioms ZilberPink.Fuchsian.SpinSquare.Permuted.not_max
#check ZilberPink.Fuchsian.SpinSquare.Permuted.equation_of_match
#print axioms ZilberPink.Fuchsian.SpinSquare.Permuted.equation_of_match
#check ZilberPink.Fuchsian.SpinSquare.Permuted.Block.Live.exists_neutral
#print axioms ZilberPink.Fuchsian.SpinSquare.Permuted.Block.Live.exists_neutral
#check ZilberPink.Fuchsian.SpinSquare.Permuted.eq_zero_of_fixed_step
#print axioms ZilberPink.Fuchsian.SpinSquare.Permuted.eq_zero_of_fixed_step
#check ZilberPink.Fuchsian.SpinSquare.Permuted.exists_local_frame
#print axioms ZilberPink.Fuchsian.SpinSquare.Permuted.exists_local_frame
#check ZilberPink.Fuchsian.SpinSquare.Permuted.live_near
#print axioms ZilberPink.Fuchsian.SpinSquare.Permuted.live_near
#check ZilberPink.Fuchsian.SpinSquare.Permuted.Block.traceless_discrepancy
#print axioms ZilberPink.Fuchsian.SpinSquare.Permuted.Block.traceless_discrepancy
#check ZilberPink.Fuchsian.SpinSquare.Permuted.Block.Identifies.neutral
#print axioms ZilberPink.Fuchsian.SpinSquare.Permuted.Block.Identifies.neutral
#check ZilberPink.Fuchsian.SpinSquare.Permuted.Blocks.Canonical.unique
#print axioms ZilberPink.Fuchsian.SpinSquare.Permuted.Blocks.Canonical.unique
#check ZilberPink.Fuchsian.SpinSquare.Permuted.localCorrections
#print axioms ZilberPink.Fuchsian.SpinSquare.Permuted.localCorrections
#check ZilberPink.Fuchsian.SpinSquare.Permuted.omits_of_blocks
#print axioms ZilberPink.Fuchsian.SpinSquare.Permuted.omits_of_blocks
#check ZilberPink.Fuchsian.SpinSquare.Permuted.exists_blocks
#print axioms ZilberPink.Fuchsian.SpinSquare.Permuted.exists_blocks
#check ZilberPink.Fuchsian.SpinSquare.Permuted.omits_six
#print axioms ZilberPink.Fuchsian.SpinSquare.Permuted.omits_six
#check ZilberPink.Fuchsian.SpinSquare.Permuted.integral_spectra_six
#print axioms ZilberPink.Fuchsian.SpinSquare.Permuted.integral_spectra_six
#check ZilberPink.Fuchsian.SpinSquare.Permuted.arithmetic_six
#print axioms ZilberPink.Fuchsian.SpinSquare.Permuted.arithmetic_six
#check ZilberPink.Fuchsian.SpinSquare.Permuted.realization_six
#print axioms ZilberPink.Fuchsian.SpinSquare.Permuted.realization_six
#check ZilberPink.Fuchsian.SpinSquare.Permuted.exists_ternary_blocks
#print axioms ZilberPink.Fuchsian.SpinSquare.Permuted.exists_ternary_blocks
#check ZilberPink.Fuchsian.SpinSquare.Permuted.omits_ternary
#print axioms ZilberPink.Fuchsian.SpinSquare.Permuted.omits_ternary
#check ZilberPink.Fuchsian.SpinSquare.Permuted.integral_spectra_ternary
#print axioms ZilberPink.Fuchsian.SpinSquare.Permuted.integral_spectra_ternary
#check ZilberPink.Fuchsian.SpinSquare.Permuted.orbit_atoms
#print axioms ZilberPink.Fuchsian.SpinSquare.Permuted.orbit_atoms
#check ZilberPink.Fuchsian.SpinSquare.Permuted.ternary_of_irreducible
#print axioms ZilberPink.Fuchsian.SpinSquare.Permuted.ternary_of_irreducible
#check ZilberPink.Fuchsian.SpinSquare.Permuted.omits_primitive
#print axioms ZilberPink.Fuchsian.SpinSquare.Permuted.omits_primitive
#check ZilberPink.Fuchsian.SpinSquare.Permuted.omits_of_ternaryIdeal
#print axioms ZilberPink.Fuchsian.SpinSquare.Permuted.omits_of_ternaryIdeal
#check ZilberPink.Fuchsian.SpinSquare.Permuted.arithmetic_ternary
#print axioms ZilberPink.Fuchsian.SpinSquare.Permuted.arithmetic_ternary
#check ZilberPink.Fuchsian.SpinSquare.Permuted.split_or_multiplier
#print axioms ZilberPink.Fuchsian.SpinSquare.Permuted.split_or_multiplier
#check ZilberPink.Fuchsian.SpinSquare.Permuted.residual_of_failure
#print axioms ZilberPink.Fuchsian.SpinSquare.Permuted.residual_of_failure
#check ZilberPink.ScottMotion.RealSites.integral_iff_residualCertificates
#print axioms ZilberPink.ScottMotion.RealSites.integral_iff_residualCertificates
#check ZilberPink.ScottMotion.RealSites.integral_iff_residualSamples
#print axioms ZilberPink.ScottMotion.RealSites.integral_iff_residualSamples
#check ZilberPink.ScottMotion.RealSites.integral_iff_residualCodes
#print axioms ZilberPink.ScottMotion.RealSites.integral_iff_residualCodes
#check ZilberPink.ScottMotion.RealSites.PoleData.integral_iff_residualCertificates
#print axioms ZilberPink.ScottMotion.RealSites.PoleData.integral_iff_residualCertificates
#check ZilberPink.ScottMotion.RealSites.PoleData.analyticZilberPink_iff_rational_of_residualCertificates
#print axioms ZilberPink.ScottMotion.RealSites.PoleData.analyticZilberPink_iff_rational_of_residualCertificates
#check ZilberPink.Fuchsian.SpinSquare.Permuted.discrepancy_derives
#print axioms ZilberPink.Fuchsian.SpinSquare.Permuted.discrepancy_derives
#check ZilberPink.Fuchsian.SpinSquare.Permuted.inner_discrepancy
#print axioms ZilberPink.Fuchsian.SpinSquare.Permuted.inner_discrepancy
#check ZilberPink.Fuchsian.SpinSquare.Rotation.skew_grade_multiple
#print axioms ZilberPink.Fuchsian.SpinSquare.Rotation.skew_grade_multiple
#check ZilberPink.Fuchsian.SpinSquare.Rotation.conjugate_grade_multiple
#print axioms ZilberPink.Fuchsian.SpinSquare.Rotation.conjugate_grade_multiple
#check ZilberPink.Fuchsian.SpinSquare.Rotation.rational_grade_multiple
#print axioms ZilberPink.Fuchsian.SpinSquare.Rotation.rational_grade_multiple
#check ZilberPink.Fuchsian.SpinSquare.Rotation.Indices.grade_high
#print axioms ZilberPink.Fuchsian.SpinSquare.Rotation.Indices.grade_high
#check ZilberPink.Fuchsian.SpinSquare.Rotation.cayley_eigen_iff
#print axioms ZilberPink.Fuchsian.SpinSquare.Rotation.cayley_eigen_iff
#check ZilberPink.Fuchsian.SpinSquare.exists_point_rotation
#print axioms ZilberPink.Fuchsian.SpinSquare.exists_point_rotation
#print ZilberPink.Coordinates.GradingLie.Closed
#print ZilberPink.Coordinates.GradingLie.step
#print ZilberPink.Coordinates.GradingLie.tower
#print ZilberPink.Coordinates.GradingLie.hull
#print ZilberPink.Coordinates.GradingLie.value
#print ZilberPink.Coordinates.GradingLie.rowRank
#print ZilberPink.Coordinates.GradingLie.rank
#print ZilberPink.Coordinates.GradingLie.MatrixTest
#print ZilberPink.Fuchsian.SpinSquare.Neutral
#print ZilberPink.Coordinates.GradingProjector.Projector
#print ZilberPink.Coordinates.GradingProjector.Cert
#print ZilberPink.Coordinates.GradingProjector.Uniform
#print ZilberPink.Coordinates.GradingProjector.Estimate
#print ZilberPink.Coordinates.GradingProjector.ComplexDenominators
#print ZilberPink.Coordinates.GradingProjector.Arithmetic
#print ZilberPink.Coordinates.GradingProjector.Loss
#print ZilberPink.ScottMotion.RealSites.remainingList
#print ZilberPink.ScottMotion.RealSites.RemainingCertificates
#check ZilberPink.Coordinates.analyticZilberPink_iff_projectors
#print axioms ZilberPink.Coordinates.analyticZilberPink_iff_projectors
#check ZilberPink.Coordinates.genericAlgebraicZilberPink_iff_projectors
#print axioms ZilberPink.Coordinates.genericAlgebraicZilberPink_iff_projectors
#check ZilberPink.Coordinates.algebraicZilberPink_iff_projectors
#print axioms ZilberPink.Coordinates.algebraicZilberPink_iff_projectors
#check ZilberPink.Coordinates.estimate_iff_matrices
#print axioms ZilberPink.Coordinates.estimate_iff_matrices
#check ZilberPink.Coordinates.analyticZilberPink_iff_rationalProjectors
#print axioms ZilberPink.Coordinates.analyticZilberPink_iff_rationalProjectors
#check ZilberPink.Coordinates.GradingProjector.exists_projector_lie
#print axioms ZilberPink.Coordinates.GradingProjector.exists_projector_lie
#check ZilberPink.Coordinates.GradingProjector.Projector.pairing
#print axioms ZilberPink.Coordinates.GradingProjector.Projector.pairing
#check ZilberPink.Coordinates.GradingProjector.Projector.commute
#print axioms ZilberPink.Coordinates.GradingProjector.Projector.commute
#check ZilberPink.Coordinates.GradingProjector.exists_cert_iff
#print axioms ZilberPink.Coordinates.GradingProjector.exists_cert_iff
#check ZilberPink.Coordinates.GradingProjector.no_persistence
#print axioms ZilberPink.Coordinates.GradingProjector.no_persistence
#check ZilberPink.Coordinates.GradingProjector.has_vector
#print axioms ZilberPink.Coordinates.GradingProjector.has_vector
#check ZilberPink.Coordinates.GradingProjector.Bound.nonDense
#print axioms ZilberPink.Coordinates.GradingProjector.Bound.nonDense
#check ZilberPink.Coordinates.GradingProjector.uniform_of_optima
#print axioms ZilberPink.Coordinates.GradingProjector.uniform_of_optima
#check ZilberPink.Coordinates.GradingProjector.analytic_iff_denominators
#print axioms ZilberPink.Coordinates.GradingProjector.analytic_iff_denominators
#check ZilberPink.Coordinates.GradingProjector.analytic_iff_estimate
#print axioms ZilberPink.Coordinates.GradingProjector.analytic_iff_estimate
#check ZilberPink.Coordinates.GradingProjector.arithmetic_iff
#print axioms ZilberPink.Coordinates.GradingProjector.arithmetic_iff
#check ZilberPink.Coordinates.GradingProjector.rational_iff
#print axioms ZilberPink.Coordinates.GradingProjector.rational_iff
#check ZilberPink.Coordinates.grading_orbit_rank
#print axioms ZilberPink.Coordinates.grading_orbit_rank
#check ZilberPink.Coordinates.GradingLie.point_normalizes
#print axioms ZilberPink.Coordinates.GradingLie.point_normalizes
#check ZilberPink.Coordinates.GradingLie.rank_le
#print axioms ZilberPink.Coordinates.GradingLie.rank_le
#check ZilberPink.Coordinates.GradingLie.closed_hull
#print axioms ZilberPink.Coordinates.GradingLie.closed_hull
#check ZilberPink.Coordinates.GradingLie.rank_generated
#print axioms ZilberPink.Coordinates.GradingLie.rank_generated
#check ZilberPink.Coordinates.GradingLie.map_generated
#print axioms ZilberPink.Coordinates.GradingLie.map_generated
#check ZilberPink.Coordinates.GradingLie.mem_conjugates_iff
#print axioms ZilberPink.Coordinates.GradingLie.mem_conjugates_iff
#check ZilberPink.Coordinates.GradingLie.exists_rows
#print axioms ZilberPink.Coordinates.GradingLie.exists_rows
#check ZilberPink.Coordinates.GradingLie.rank_of_span
#print axioms ZilberPink.Coordinates.GradingLie.rank_of_span
#check ZilberPink.Coordinates.GradingLie.rank_of_polarized
#print axioms ZilberPink.Coordinates.GradingLie.rank_of_polarized
#check ZilberPink.Coordinates.GradingLie.rank_max
#print axioms ZilberPink.Coordinates.GradingLie.rank_max
#check ZilberPink.Coordinates.GradingLie.pair_eq
#print axioms ZilberPink.Coordinates.GradingLie.pair_eq
#check ZilberPink.Coordinates.GradingLie.analytic_iff_matrices
#print axioms ZilberPink.Coordinates.GradingLie.analytic_iff_matrices
#check ZilberPink.Coordinates.WeightedVariation.countable_selfMatch
#print axioms ZilberPink.Coordinates.WeightedVariation.countable_selfMatch
#check ZilberPink.Legendre.ModularValuation.ArrayData.curve_ranks
#print axioms ZilberPink.Legendre.ModularValuation.ArrayData.curve_ranks
#check ZilberPink.Legendre.ModularValuation.ArrayData.infinite_drop
#print axioms ZilberPink.Legendre.ModularValuation.ArrayData.infinite_drop
#check ZilberPink.Legendre.ModularValuation.ArrayData.infinite_full
#print axioms ZilberPink.Legendre.ModularValuation.ArrayData.infinite_full
#check ZilberPink.Fuchsian.SpinSquare.exists_inner
#print axioms ZilberPink.Fuchsian.SpinSquare.exists_inner
#check ZilberPink.Fuchsian.SpinSquare.exists_scalar
#print axioms ZilberPink.Fuchsian.SpinSquare.exists_scalar
#check ZilberPink.Fuchsian.SpinSquare.pieces_eq_top
#print axioms ZilberPink.Fuchsian.SpinSquare.pieces_eq_top
#check ZilberPink.Fuchsian.SpinSquare.equation_of_isom
#print axioms ZilberPink.Fuchsian.SpinSquare.equation_of_isom
#check ZilberPink.Fuchsian.SpinSquare.moving_column
#print axioms ZilberPink.Fuchsian.SpinSquare.moving_column
#check ZilberPink.Fuchsian.SpinSquare.Neutral.remark
#print axioms ZilberPink.Fuchsian.SpinSquare.Neutral.remark
#check ZilberPink.Fuchsian.SpinSquare.exists_neutral
#print axioms ZilberPink.Fuchsian.SpinSquare.exists_neutral
#check ZilberPink.Fuchsian.SpinSquare.omits_three
#print axioms ZilberPink.Fuchsian.SpinSquare.omits_three
#check ZilberPink.Fuchsian.SpinSquare.of_rank_le_three
#print axioms ZilberPink.Fuchsian.SpinSquare.of_rank_le_three
#check ZilberPink.Fuchsian.SpinSquare.integral_spectra_le_three
#print axioms ZilberPink.Fuchsian.SpinSquare.integral_spectra_le_three
#check ZilberPink.Fuchsian.SpinSquare.realization_le_three
#print axioms ZilberPink.Fuchsian.SpinSquare.realization_le_three
#check ZilberPink.PlaneBranch.exists_loops
#print axioms ZilberPink.PlaneBranch.exists_loops
#check ZilberPink.Fuchsian.SpinSquare.paired_return
#print axioms ZilberPink.Fuchsian.SpinSquare.paired_return
#check ZilberPink.Fuchsian.SpinSquare.scalar_of_axis
#print axioms ZilberPink.Fuchsian.SpinSquare.scalar_of_axis
#check ZilberPink.Fuchsian.SpinSquare.Branch.paired_powers
#print axioms ZilberPink.Fuchsian.SpinSquare.Branch.paired_powers
#check ZilberPink.Fuchsian.SpinSquare.Branch.transfer_spectrum
#print axioms ZilberPink.Fuchsian.SpinSquare.Branch.transfer_spectrum
#check ZilberPink.Fuchsian.SpinSquare.Branch.algebraic_spectrum
#print axioms ZilberPink.Fuchsian.SpinSquare.Branch.algebraic_spectrum
#check ZilberPink.OrbitDescent.Jet.GermPair.inv
#print axioms ZilberPink.OrbitDescent.Jet.GermPair.inv
#check ZilberPink.Fuchsian.SpinSquare.Branch.exists_simple
#print axioms ZilberPink.Fuchsian.SpinSquare.Branch.exists_simple
#check ZilberPink.Fuchsian.SpinSquare.Branch.conjugate
#print axioms ZilberPink.Fuchsian.SpinSquare.Branch.conjugate
#check ZilberPink.Fuchsian.SpinSquare.Branch.omitsDisks
#print axioms ZilberPink.Fuchsian.SpinSquare.Branch.omitsDisks
#check ZilberPink.Fuchsian.SpinSquare.Branch.integral_spectra
#print axioms ZilberPink.Fuchsian.SpinSquare.Branch.integral_spectra
#check ZilberPink.Fuchsian.SpinSquare.omits_of_isotropic
#print axioms ZilberPink.Fuchsian.SpinSquare.omits_of_isotropic
#check ZilberPink.Fuchsian.SpinSquare.integral_spectra_of_isotropic
#print axioms ZilberPink.Fuchsian.SpinSquare.integral_spectra_of_isotropic
#check ZilberPink.Fuchsian.SpinSquare.realization_of_isotropic
#print axioms ZilberPink.Fuchsian.SpinSquare.realization_of_isotropic
#check ZilberPink.Fuchsian.SpinSquare.anisotropic_meridian
#print axioms ZilberPink.Fuchsian.SpinSquare.anisotropic_meridian
#check ZilberPink.Fuchsian.SpinSquare.omits_of_infinite_meridian
#print axioms ZilberPink.Fuchsian.SpinSquare.omits_of_infinite_meridian
#check ZilberPink.Fuchsian.SpinSquare.exists_branch
#print axioms ZilberPink.Fuchsian.SpinSquare.exists_branch
#check ZilberPink.Fuchsian.SpinSquare.equation_of_axis
#print axioms ZilberPink.Fuchsian.SpinSquare.equation_of_axis
#check ZilberPink.Coordinates.WeightedVariation.countable_cover_orbitMatch
#print axioms ZilberPink.Coordinates.WeightedVariation.countable_cover_orbitMatch
#check ZilberPink.Coordinates.ProjectiveModel.StableOverAlgebraics.scalarGraph_of_algebraic_values
#print axioms ZilberPink.Coordinates.ProjectiveModel.StableOverAlgebraics.scalarGraph_of_algebraic_values
#check ZilberPink.Coordinates.EllipticField.algebraic_value
#print axioms ZilberPink.Coordinates.EllipticField.algebraic_value
#check ZilberPink.Coordinates.EllipticField.principal_arithmetic_graph
#print axioms ZilberPink.Coordinates.EllipticField.principal_arithmetic_graph
#check ZilberPink.Coordinates.EllipticField.classes_conjugate
#print axioms ZilberPink.Coordinates.EllipticField.classes_conjugate
#check ZilberPink.Coordinates.EllipticField.period_zero
#print axioms ZilberPink.Coordinates.EllipticField.period_zero
#check ZilberPink.Coordinates.EllipticField.Blocks.excess
#print axioms ZilberPink.Coordinates.EllipticField.Blocks.excess
#check ZilberPink.Coordinates.EllipticField.Separated.finiteOptima_of_square
#print axioms ZilberPink.Coordinates.EllipticField.Separated.finiteOptima_of_square
#check ZilberPink.Coordinates.EllipticField.principal_specials
#print axioms ZilberPink.Coordinates.EllipticField.principal_specials
#check ZilberPink.Coordinates.EllipticField.principal_square
#print axioms ZilberPink.Coordinates.EllipticField.principal_square
#check ZilberPink.Coordinates.EllipticField.principal_powers_iff
#print axioms ZilberPink.Coordinates.EllipticField.principal_powers_iff
#check ZilberPink.Coordinates.MovingField.generic_gain
#print axioms ZilberPink.Coordinates.MovingField.generic_gain
#check ZilberPink.Coordinates.MovingField.gain_zero
#print axioms ZilberPink.Coordinates.MovingField.gain_zero
#check ZilberPink.Coordinates.MovingField.drop_le
#print axioms ZilberPink.Coordinates.MovingField.drop_le
#check ZilberPink.Coordinates.MovingField.special_subset
#print axioms ZilberPink.Coordinates.MovingField.special_subset
#check ZilberPink.Coordinates.MovingField.optima_subset
#print axioms ZilberPink.Coordinates.MovingField.optima_subset
#check ZilberPink.Coordinates.MovingField.arithmeticSpecials
#print axioms ZilberPink.Coordinates.MovingField.arithmeticSpecials
#check ZilberPink.Coordinates.EllipticField.principal_moving_specials
#print axioms ZilberPink.Coordinates.EllipticField.principal_moving_specials
#check ZilberPink.Coordinates.EllipticField.principal_full_excess
#print axioms ZilberPink.Coordinates.EllipticField.principal_full_excess
#check ZilberPink.Fuchsian.SpinSquare.Isom.torus
#print axioms ZilberPink.Fuchsian.SpinSquare.Isom.torus
#check ZilberPink.Fuchsian.SpinSquare.rotation_basis
#print axioms ZilberPink.Fuchsian.SpinSquare.rotation_basis
#check ZilberPink.Fuchsian.SpinSquare.Drift.implicit
#print axioms ZilberPink.Fuchsian.SpinSquare.Drift.implicit
#check ZilberPink.Fuchsian.SpinSquare.motion_of_solution
#print axioms ZilberPink.Fuchsian.SpinSquare.motion_of_solution
#check ZilberPink.Fuchsian.SpinSquare.cleared_comparison
#print axioms ZilberPink.Fuchsian.SpinSquare.cleared_comparison
#check ZilberPink.Fuchsian.SpinSquare.comparison_agrees
#print axioms ZilberPink.Fuchsian.SpinSquare.comparison_agrees
#check ZilberPink.Fuchsian.SpinSquare.MovingRay.coherent
#print axioms ZilberPink.Fuchsian.SpinSquare.MovingRay.coherent
#check ZilberPink.Fuchsian.SpinSquare.Neutral.unique
#print axioms ZilberPink.Fuchsian.SpinSquare.Neutral.unique
#check ZilberPink.Fuchsian.SpinSquare.localCorrections
#print axioms ZilberPink.Fuchsian.SpinSquare.localCorrections
#check ZilberPink.Fuchsian.SpinSquare.omits_of_dimension_le_five
#print axioms ZilberPink.Fuchsian.SpinSquare.omits_of_dimension_le_five
#check ZilberPink.Fuchsian.SpinSquare.integral_spectra_of_dimension_le_five
#print axioms ZilberPink.Fuchsian.SpinSquare.integral_spectra_of_dimension_le_five
#check ZilberPink.Fuchsian.Infinitesimal.omitsDisks_iff_localCorrections
#print axioms ZilberPink.Fuchsian.Infinitesimal.omitsDisks_iff_localCorrections
#check ZilberPink.ScottMotion.RealSites.integral_iff_remainingSamples
#print axioms ZilberPink.ScottMotion.RealSites.integral_iff_remainingSamples
#check ZilberPink.ScottMotion.RealSites.integral_iff_remainingCertificates
#print axioms ZilberPink.ScottMotion.RealSites.integral_iff_remainingCertificates
#check ZilberPink.ScottMotion.RealSites.integral_iff_remainingCodes
#print axioms ZilberPink.ScottMotion.RealSites.integral_iff_remainingCodes
#check ZilberPink.ScottMotion.RealSites.analyticZilberPink_iff_rational_of_remainingCertificates
#print axioms ZilberPink.ScottMotion.RealSites.analyticZilberPink_iff_rational_of_remainingCertificates
#check ZilberPink.ScottMotion.RealSites.PoleData.integral_iff_remainingCertificates
#print axioms ZilberPink.ScottMotion.RealSites.PoleData.integral_iff_remainingCertificates
#check ZilberPink.ScottMotion.RealSites.PoleData.analyticZilberPink_iff_rational_of_remainingCertificates
#print axioms ZilberPink.ScottMotion.RealSites.PoleData.analyticZilberPink_iff_rational_of_remainingCertificates
#check ZilberPink.Coordinates.GradingProjector.exists_marked_group
#print axioms ZilberPink.Coordinates.GradingProjector.exists_marked_group
#check ZilberPink.Coordinates.GradingProjector.exists_marked_lie
#print axioms ZilberPink.Coordinates.GradingProjector.exists_marked_lie
#check ZilberPink.Coordinates.GradingProjector.Projector.transport
#print axioms ZilberPink.Coordinates.GradingProjector.Projector.transport
#check ZilberPink.Coordinates.GradingProjector.Projector.exists_marked
#print axioms ZilberPink.Coordinates.GradingProjector.Projector.exists_marked
#check ZilberPink.Coordinates.GradingProjector.cert_of_clears
#print axioms ZilberPink.Coordinates.GradingProjector.cert_of_clears
#check ZilberPink.Coordinates.GradingProjector.uniform_cert
#print axioms ZilberPink.Coordinates.GradingProjector.uniform_cert
#check ZilberPink.Fuchsian.Infinitesimal.SolvesAt.setTrace
#print axioms ZilberPink.Fuchsian.Infinitesimal.SolvesAt.setTrace
#check ZilberPink.Fuchsian.Infinitesimal.extend_ordinary
#print axioms ZilberPink.Fuchsian.Infinitesimal.extend_ordinary
#check ZilberPink.Fuchsian.Infinitesimal.LocalCorrections.solution
#print axioms ZilberPink.Fuchsian.Infinitesimal.LocalCorrections.solution
#check ZilberPink.Fuchsian.Infinitesimal.gauge_velocity
#print axioms ZilberPink.Fuchsian.Infinitesimal.gauge_velocity
#check ZilberPink.Fuchsian.Infinitesimal.tracePrimitive_logarithmic
#print axioms ZilberPink.Fuchsian.Infinitesimal.tracePrimitive_logarithmic
#check ZilberPink.Fuchsian.Infinitesimal.Equations.arithVel_clears
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.arithVel_clears
#check ZilberPink.Fuchsian.Infinitesimal.localCorrections_iff_solution
#print axioms ZilberPink.Fuchsian.Infinitesimal.localCorrections_iff_solution
#check ZilberPink.Fuchsian.Infinitesimal.omitsDisks_iff_solutions
#print axioms ZilberPink.Fuchsian.Infinitesimal.omitsDisks_iff_solutions
#check ZilberPink.Fuchsian.Infinitesimal.omitsDisks_of_localCorrections
#print axioms ZilberPink.Fuchsian.Infinitesimal.omitsDisks_of_localCorrections
#check ZilberPink.Coordinates.JointGrowth.gain_pair
#print axioms ZilberPink.Coordinates.JointGrowth.gain_pair
#check ZilberPink.Fuchsian.SpinSquare.Rotation.space_eq_top
#print axioms ZilberPink.Fuchsian.SpinSquare.Rotation.space_eq_top
#check ZilberPink.Fuchsian.SpinSquare.Rotation.near_cayley
#print axioms ZilberPink.Fuchsian.SpinSquare.Rotation.near_cayley
#check ZilberPink.Fuchsian.SpinSquare.exists_coordinate
#print axioms ZilberPink.Fuchsian.SpinSquare.exists_coordinate
#check ZilberPink.Fuchsian.SpinSquare.scalar_of_ray
#print axioms ZilberPink.Fuchsian.SpinSquare.scalar_of_ray
#check ZilberPink.Fuchsian.SpinSquare.adjust_neutral
#print axioms ZilberPink.Fuchsian.SpinSquare.adjust_neutral
#check ZilberPink.Fuchsian.SpinSquare.Neutral.constant
#print axioms ZilberPink.Fuchsian.SpinSquare.Neutral.constant
#check ZilberPink.Coordinates.PairDrop.triple_block
#print axioms ZilberPink.Coordinates.PairDrop.triple_block
#check ZilberPink.Coordinates.PairDrop.triple_max
#print axioms ZilberPink.Coordinates.PairDrop.triple_max
#check ZilberPink.Coordinates.PairDrop.max_iff
#print axioms ZilberPink.Coordinates.PairDrop.max_iff
#check ZilberPink.Coordinates.PairDrop.lt_iff
#print axioms ZilberPink.Coordinates.PairDrop.lt_iff
#check ZilberPink.Coordinates.PairDrop.arithmetic_iff
#print axioms ZilberPink.Coordinates.PairDrop.arithmetic_iff
#check ZilberPink.Coordinates.PairDrop.square_iff_lists
#print axioms ZilberPink.Coordinates.PairDrop.square_iff_lists
#check ZilberPink.Coordinates.PairDrop.power_arithmetic
#print axioms ZilberPink.Coordinates.PairDrop.power_arithmetic
#check ZilberPink.Coordinates.PairDrop.moving_arithmetic
#print axioms ZilberPink.Coordinates.PairDrop.moving_arithmetic
#check ZilberPink.Coordinates.PairDrop.powers_iff
#print axioms ZilberPink.Coordinates.PairDrop.powers_iff
#check ZilberPink.Coordinates.PairDrop.joint_of_arithmeticTest
#print axioms ZilberPink.Coordinates.PairDrop.joint_of_arithmeticTest
#check ZilberPink.Coordinates.PairDrop.finite_pullbacks
#print axioms ZilberPink.Coordinates.PairDrop.finite_pullbacks
#print ZilberPink.Coordinates.GenericPeriodModels
#print ZilberPink.Coordinates.GenericFactoredZilberPink
#print ZilberPink.Coordinates.GenericAlgebraicZilberPink
#print ZilberPink.Coordinates.JointGrowth.PairBound
#print ZilberPink.Coordinates.JointGrowth.ComplexPairs
#print ZilberPink.Coordinates.JointGrowth.RationalPairs
#print ZilberPink.Legendre.RealCM.Linked
#print ZilberPink.Legendre.RealCM.LinkedDirections
#print ZilberPink.Legendre.RealCM.AlgebraicRay
#check ZilberPink.Coordinates.analyticZilberPink_iff_genericFactored
#print axioms ZilberPink.Coordinates.analyticZilberPink_iff_genericFactored
#check ZilberPink.Coordinates.analyticZilberPink_iff_pairs
#print axioms ZilberPink.Coordinates.analyticZilberPink_iff_pairs
#check ZilberPink.Coordinates.genericAlgebraicZilberPink_iff_pairs
#print axioms ZilberPink.Coordinates.genericAlgebraicZilberPink_iff_pairs
#check ZilberPink.Coordinates.algebraicZilberPink_iff_pairs
#print axioms ZilberPink.Coordinates.algebraicZilberPink_iff_pairs
#check ZilberPink.Coordinates.analyticZilberPink_iff_rationalPairs
#print axioms ZilberPink.Coordinates.analyticZilberPink_iff_rationalPairs
#check ZilberPink.Coordinates.algebraicZilberPink_iff_genericAlgebraic
#print axioms ZilberPink.Coordinates.algebraicZilberPink_iff_genericAlgebraic
#check ZilberPink.Coordinates.JointGrowth.pair_max
#print axioms ZilberPink.Coordinates.JointGrowth.pair_max
#check ZilberPink.Coordinates.JointGrowth.bound_iff_pair
#print axioms ZilberPink.Coordinates.JointGrowth.bound_iff_pair
#check ZilberPink.Precision.LowReal.Root.unique
#print axioms ZilberPink.Precision.LowReal.Root.unique
#check ZilberPink.Precision.LowReal.Root.real
#print axioms ZilberPink.Precision.LowReal.Root.real
#check ZilberPink.Precision.LowReal.real_gap
#print axioms ZilberPink.Precision.LowReal.real_gap
#check ZilberPink.Precision.LowReal.almost_real_gap
#print axioms ZilberPink.Precision.LowReal.almost_real_gap
#check ZilberPink.Precision.LowReal.exists_residue_prime
#print axioms ZilberPink.Precision.LowReal.exists_residue_prime
#check ZilberPink.Precision.RealScale.Data.exact_real_tuple
#print axioms ZilberPink.Precision.RealScale.Data.exact_real_tuple
#check ZilberPink.Precision.RealScale.Data.exists_real_avoiding
#print axioms ZilberPink.Precision.RealScale.Data.exists_real_avoiding
#check ZilberPink.Legendre.RealCM.oblique_direction
#print axioms ZilberPink.Legendre.RealCM.oblique_direction
#check ZilberPink.Legendre.RealCM.LinkedDirections.finite_off_two
#print axioms ZilberPink.Legendre.RealCM.LinkedDirections.finite_off_two
#check ZilberPink.Legendre.RealCM.finite_optima_of_slopes
#print axioms ZilberPink.Legendre.RealCM.finite_optima_of_slopes
#check ZilberPink.Legendre.RealCM.finite_optima_of_real_rays
#print axioms ZilberPink.Legendre.RealCM.finite_optima_of_real_rays
#check ZilberPink.Legendre.RealCM.finite_CMs_of_different_ratios
#print axioms ZilberPink.Legendre.RealCM.finite_CMs_of_different_ratios
#check ZilberPink.Legendre.RealCM.finite_optima_differences
#print axioms ZilberPink.Legendre.RealCM.finite_optima_differences
#check ZilberPink.Legendre.RealCM.rational_hypersurface_of_slopes
#print axioms ZilberPink.Legendre.RealCM.rational_hypersurface_of_slopes
#check ZilberPink.Coordinates.ZariskiSamples.countable_closed_restrictions
#print axioms ZilberPink.Coordinates.ZariskiSamples.countable_closed_restrictions
#check ZilberPink.Coordinates.ZariskiSamples.exists_generic
#print axioms ZilberPink.Coordinates.ZariskiSamples.exists_generic
#check ZilberPink.Coordinates.JointGrowth.exists_equalGains
#print axioms ZilberPink.Coordinates.JointGrowth.exists_equalGains
#check ZilberPink.Coordinates.JointGrowth.bound_iff_sequence
#print axioms ZilberPink.Coordinates.JointGrowth.bound_iff_sequence
#check ZilberPink.Coordinates.JointGrowth.analyticZilberPink_iff_sequences
#print axioms ZilberPink.Coordinates.JointGrowth.analyticZilberPink_iff_sequences
#check ZilberPink.Coordinates.JointGrowth.rationalPointTest_iff_sequences
#print axioms ZilberPink.Coordinates.JointGrowth.rationalPointTest_iff_sequences
#check ZilberPink.Coordinates.JointGrowth.arithmeticTest_iff_sequences
#print axioms ZilberPink.Coordinates.JointGrowth.arithmeticTest_iff_sequences
#check ZilberPink.Coordinates.PairGain.semisimple_point_derived
#print axioms ZilberPink.Coordinates.PairGain.semisimple_point_derived
#check ZilberPink.Coordinates.PairGain.axis_rank_le
#print axioms ZilberPink.Coordinates.PairGain.axis_rank_le
#check ZilberPink.Coordinates.JointGrowth.dense_pair_bound
#print axioms ZilberPink.Coordinates.JointGrowth.dense_pair_bound
#check ZilberPink.Coordinates.JointGrowth.bound_iff_one
#print axioms ZilberPink.Coordinates.JointGrowth.bound_iff_one
#check ZilberPink.Coordinates.JointGrowth.analyticZilberPink_iff_pairs
#print axioms ZilberPink.Coordinates.JointGrowth.analyticZilberPink_iff_pairs
#check ZilberPink.Coordinates.JointGrowth.rationalPointTest_iff_pairs
#print axioms ZilberPink.Coordinates.JointGrowth.rationalPointTest_iff_pairs
#check ZilberPink.Coordinates.JointGrowth.arithmeticTest_iff_pairs
#print axioms ZilberPink.Coordinates.JointGrowth.arithmeticTest_iff_pairs
#check ZilberPink.Coordinates.JointGrowth.exists_affineRanks
#print axioms ZilberPink.Coordinates.JointGrowth.exists_affineRanks
#check ZilberPink.Coordinates.JointGrowth.analyticZilberPink_iff_affineRanks
#print axioms ZilberPink.Coordinates.JointGrowth.analyticZilberPink_iff_affineRanks
#check ZilberPink.Coordinates.JointGrowth.rationalPointTest_iff_affineRanks
#print axioms ZilberPink.Coordinates.JointGrowth.rationalPointTest_iff_affineRanks
#check ZilberPink.Coordinates.JointGrowth.arithmeticTest_iff_affineRanks
#print axioms ZilberPink.Coordinates.JointGrowth.arithmeticTest_iff_affineRanks
#check ZilberPink.Coordinates.PairGain.restriction_plus
#print axioms ZilberPink.Coordinates.PairGain.restriction_plus
#check ZilberPink.Coordinates.FrozenOne.exists_finite_samples
#print axioms ZilberPink.Coordinates.FrozenOne.exists_finite_samples
#check ZilberPink.Coordinates.FrozenOne.fixed_of_square
#print axioms ZilberPink.Coordinates.FrozenOne.fixed_of_square
#check ZilberPink.Coordinates.FrozenOne.zilberPink_of_moving_square
#print axioms ZilberPink.Coordinates.FrozenOne.zilberPink_of_moving_square
#check ZilberPink.Coordinates.Variation.MonodromySplit.finiteOptima_of_represented_square
#print axioms ZilberPink.Coordinates.Variation.MonodromySplit.finiteOptima_of_represented_square
#check ZilberPink.Coordinates.Variation.MovingLoopRealization.finiteOptima_of_square
#print axioms ZilberPink.Coordinates.Variation.MovingLoopRealization.finiteOptima_of_square
#check ZilberPink.Coordinates.FrozenOne.moving_arithmetic_square
#print axioms ZilberPink.Coordinates.FrozenOne.moving_arithmetic_square
#check ZilberPink.Coordinates.FrozenOne.square_iff_competitors_loss
#print axioms ZilberPink.Coordinates.FrozenOne.square_iff_competitors_loss
#check ZilberPink.Legendre.ModularValuation.polynomial_coeff
#print axioms ZilberPink.Legendre.ModularValuation.polynomial_coeff
#check ZilberPink.Legendre.ModularValuation.periodMatch_iff
#print axioms ZilberPink.Legendre.ModularValuation.periodMatch_iff
#check ZilberPink.Legendre.ModularValuation.exists_over_prime
#print axioms ZilberPink.Legendre.ModularValuation.exists_over_prime
#check ZilberPink.Legendre.ModularValuation.exists_array
#print axioms ZilberPink.Legendre.ModularValuation.exists_array
#check ZilberPink.Legendre.ModularValuation.ArrayData.pattern
#print axioms ZilberPink.Legendre.ModularValuation.ArrayData.pattern
#check ZilberPink.Legendre.ModularValuation.Pattern.rank_bound
#print axioms ZilberPink.Legendre.ModularValuation.Pattern.rank_bound
#check ZilberPink.Legendre.ModularValuation.Pattern.optima_eq
#print axioms ZilberPink.Legendre.ModularValuation.Pattern.optima_eq
#check ZilberPink.Legendre.ModularValuation.Pattern.arithmeticPoints
#print axioms ZilberPink.Legendre.ModularValuation.Pattern.arithmeticPoints
#check ZilberPink.Legendre.ModularValuation.Pattern.coincidences_empty
#print axioms ZilberPink.Legendre.ModularValuation.Pattern.coincidences_empty
#check ZilberPink.Legendre.ModularValuation.exists_arithmetic_curve
#print axioms ZilberPink.Legendre.ModularValuation.exists_arithmetic_curve
#check ZilberPink.Legendre.ModularValuation.Pattern.zilberPink
#print axioms ZilberPink.Legendre.ModularValuation.Pattern.zilberPink
#check ZilberPink.Legendre.ModularValuation.exists_smooth_system
#print axioms ZilberPink.Legendre.ModularValuation.exists_smooth_system
#check ZilberPink.Fuchsian.SpinSquare.Isometry.decompose
#print axioms ZilberPink.Fuchsian.SpinSquare.Isometry.decompose
#check ZilberPink.Fuchsian.SpinSquare.SplitForm.high
#print axioms ZilberPink.Fuchsian.SpinSquare.SplitForm.high
#check ZilberPink.Fuchsian.SpinSquare.SplitForm.top
#print axioms ZilberPink.Fuchsian.SpinSquare.SplitForm.top
#check ZilberPink.Fuchsian.SpinSquare.exists_root
#print axioms ZilberPink.Fuchsian.SpinSquare.exists_root
#check ZilberPink.Fuchsian.SpinSquare.exists_roots
#print axioms ZilberPink.Fuchsian.SpinSquare.exists_roots
#check ZilberPink.Fuchsian.SpinSquare.Roots.atlas
#print axioms ZilberPink.Fuchsian.SpinSquare.Roots.atlas
#check ZilberPink.Fuchsian.SpinSquare.Roots.transport
#print axioms ZilberPink.Fuchsian.SpinSquare.Roots.transport
#check ZilberPink.Fuchsian.SpinSquare.Roots.trace_square
#print axioms ZilberPink.Fuchsian.SpinSquare.Roots.trace_square
#check ZilberPink.Fuchsian.SpinSquare.Roots.character
#print axioms ZilberPink.Fuchsian.SpinSquare.Roots.character
#check ZilberPink.Fuchsian.SpinSquare.omits_of_splitForm
#print axioms ZilberPink.Fuchsian.SpinSquare.omits_of_splitForm
#check ZilberPink.Fuchsian.SpinSquare.omits_of_lattice
#print axioms ZilberPink.Fuchsian.SpinSquare.omits_of_lattice
#check ZilberPink.Fuchsian.SpinSquare.integral_spectra
#print axioms ZilberPink.Fuchsian.SpinSquare.integral_spectra
#check ZilberPink.Fuchsian.SpinSquare.realization
#print axioms ZilberPink.Fuchsian.SpinSquare.realization
#check ZilberPink.Coordinates.Variation.closure_meridians_except
#print axioms ZilberPink.Coordinates.Variation.closure_meridians_except
#check ZilberPink.Fuchsian.SpinSquare.Standard.lift
#print axioms ZilberPink.Fuchsian.SpinSquare.Standard.lift
#check ZilberPink.Fuchsian.SpinSquare.Standard.rational_lift
#print axioms ZilberPink.Fuchsian.SpinSquare.Standard.rational_lift
#check ZilberPink.Fuchsian.SpinSquare.TraceSquare.lift
#print axioms ZilberPink.Fuchsian.SpinSquare.TraceSquare.lift
#check ZilberPink.Fuchsian.SpinSquare.exists_integral_basis
#print axioms ZilberPink.Fuchsian.SpinSquare.exists_integral_basis
#check ZilberPink.Fuchsian.SpinSquare.Isotropic.coordinates
#print axioms ZilberPink.Fuchsian.SpinSquare.Isotropic.coordinates
#check ZilberPink.Fuchsian.SpinSquare.exists_split_lattice
#print axioms ZilberPink.Fuchsian.SpinSquare.exists_split_lattice
#check ZilberPink.Fuchsian.SpinSquare.isotropic_of_unipotent
#print axioms ZilberPink.Fuchsian.SpinSquare.isotropic_of_unipotent
#check ZilberPink.Fuchsian.SpinSquare.isotropic_of_monodromy
#print axioms ZilberPink.Fuchsian.SpinSquare.isotropic_of_monodromy
#check ZilberPink.Fuchsian.SpinSquare.omits_of_generators
#print axioms ZilberPink.Fuchsian.SpinSquare.omits_of_generators
#check ZilberPink.Fuchsian.SpinSquare.omits_of_projective_unipotents
#print axioms ZilberPink.Fuchsian.SpinSquare.omits_of_projective_unipotents
#check ZilberPink.Fuchsian.SpinSquare.omits_of_square_meridians
#print axioms ZilberPink.Fuchsian.SpinSquare.omits_of_square_meridians
#check ZilberPink.Fuchsian.SpinSquare.omits_of_projective_meridians
#print axioms ZilberPink.Fuchsian.SpinSquare.omits_of_projective_meridians
#check ZilberPink.Fuchsian.SpinSquare.omits_of_unipotent_meridians
#print axioms ZilberPink.Fuchsian.SpinSquare.omits_of_unipotent_meridians
#check ZilberPink.Fuchsian.SpinSquare.integral_spectra_of_meridians
#print axioms ZilberPink.Fuchsian.SpinSquare.integral_spectra_of_meridians
#check ZilberPink.Fuchsian.SpinSquare.realization_of_meridians
#print axioms ZilberPink.Fuchsian.SpinSquare.realization_of_meridians
#check ZilberPink.Coordinates.OwnEnvelope.gain_power
#print axioms ZilberPink.Coordinates.OwnEnvelope.gain_power
#check ZilberPink.Coordinates.OwnEnvelope.generic_excess
#print axioms ZilberPink.Coordinates.OwnEnvelope.generic_excess
#check ZilberPink.Coordinates.OwnEnvelope.rationalPointTest_iff
#print axioms ZilberPink.Coordinates.OwnEnvelope.rationalPointTest_iff
#check ZilberPink.Coordinates.OwnEnvelope.excess_le_marking_loss
#print axioms ZilberPink.Coordinates.OwnEnvelope.excess_le_marking_loss
#check ZilberPink.Coordinates.OwnEnvelope.of_pointBound
#print axioms ZilberPink.Coordinates.OwnEnvelope.of_pointBound
#check ZilberPink.Coordinates.OwnEnvelope.unbounded_with_constants
#print axioms ZilberPink.Coordinates.OwnEnvelope.unbounded_with_constants
#check ZilberPink.Coordinates.OwnEnvelope.rationalPointTest_iff_directions
#print axioms ZilberPink.Coordinates.OwnEnvelope.rationalPointTest_iff_directions
#check ZilberPink.Coordinates.OwnEnvelope.rationalPointTest_iff_movesOrGerm
#print axioms ZilberPink.Coordinates.OwnEnvelope.rationalPointTest_iff_movesOrGerm
#print ZilberPink.Coordinates.JointGrowth.ComplexLists
#print ZilberPink.Coordinates.JointGrowth.RationalGrowth
#print ZilberPink.Coordinates.PointExcess.SmallOnRays
#print ZilberPink.Coordinates.PointExcess.HasMonodromyRanks
#print ZilberPink.Fuchsian.PrimitiveMotion.systems
#print ZilberPink.Fuchsian.PrimitiveMotion.BoundedTest
#print ZilberPink.Coordinates.LinearCertificate.OverIdeal
#print ZilberPink.Coordinates.LinearCertificate.MinorTest
#print ZilberPink.Coordinates.LinearCertificate.MinorOutside
#print ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.IntegerCertificate.FiniteTest
#print ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.IntegerCertificate.GeneratorTest
#print ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.IntegerCertificate.inputs
#print ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.IntegerCertificate.code
#print ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.IntegerCertificate.ideal
#print ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.IntegerCertificate.passes
#print ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.IntegerCertificate.Accepts
#print ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.IntegerCertificate.Avoids
#check ZilberPink.Coordinates.algebraicZilberPink_iff_growth
#print axioms ZilberPink.Coordinates.algebraicZilberPink_iff_growth
#check ZilberPink.Coordinates.analyticZilberPink_iff_rationalGrowth
#print axioms ZilberPink.Coordinates.analyticZilberPink_iff_rationalGrowth
#check ZilberPink.Coordinates.TupleOrbit.mem_closure
#print axioms ZilberPink.Coordinates.TupleOrbit.mem_closure
#check ZilberPink.Coordinates.LinearCertificate.overIdeal_iff
#print axioms ZilberPink.Coordinates.LinearCertificate.overIdeal_iff
#check ZilberPink.Coordinates.LinearCertificate.block_iff
#print axioms ZilberPink.Coordinates.LinearCertificate.block_iff
#check ZilberPink.Coordinates.LinearCertificate.minorTest_iff
#print axioms ZilberPink.Coordinates.LinearCertificate.minorTest_iff
#check ZilberPink.Coordinates.LinearCertificate.minorOutside_iff
#print axioms ZilberPink.Coordinates.LinearCertificate.minorOutside_iff
#check ZilberPink.Fuchsian.PrimitiveMotion.omissionTest_iff_bounded
#print axioms ZilberPink.Fuchsian.PrimitiveMotion.omissionTest_iff_bounded
#check ZilberPink.Fuchsian.PrimitiveMotion.boundedTest_iff
#print axioms ZilberPink.Fuchsian.PrimitiveMotion.boundedTest_iff
#check ZilberPink.ArithmeticDerivation.IntegerRelations.finite_integer_equations
#print axioms ZilberPink.ArithmeticDerivation.IntegerRelations.finite_integer_equations
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.IntegerCertificate.integral_iff_generators
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.IntegerCertificate.integral_iff_generators
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.IntegerCertificate.integral_iff_minors
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.IntegerCertificate.integral_iff_minors
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.IntegerCertificate.integral_iff
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.IntegerCertificate.integral_iff
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.IntegerCertificate.certificate_iff
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.IntegerCertificate.certificate_iff
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.IntegerCertificate.countable_inputs
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.IntegerCertificate.countable_inputs
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.IntegerCertificate.integral_iff_inputs
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.IntegerCertificate.integral_iff_inputs
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.IntegerCertificate.inputs_iff_minors
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.IntegerCertificate.inputs_iff_minors
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.IntegerCertificate.Accepts.near
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.IntegerCertificate.Accepts.near
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.IntegerCertificate.certified_specializes
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.IntegerCertificate.certified_specializes
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.IntegerCertificate.integral_specializes
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.IntegerCertificate.integral_specializes
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.IntegerCertificate.spectra_subset
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.IntegerCertificate.spectra_subset
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.IntegerCertificate.generators_ker
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.IntegerCertificate.generators_ker
#check ZilberPink.Coordinates.JointGrowth.eventually_affine
#print axioms ZilberPink.Coordinates.JointGrowth.eventually_affine
#check ZilberPink.Coordinates.JointGrowth.attained_inside
#print axioms ZilberPink.Coordinates.JointGrowth.attained_inside
#check ZilberPink.Coordinates.JointGrowth.period_le_slope
#print axioms ZilberPink.Coordinates.JointGrowth.period_le_slope
#check ZilberPink.Coordinates.JointGrowth.slope_eq_of_full
#print axioms ZilberPink.Coordinates.JointGrowth.slope_eq_of_full
#check ZilberPink.Coordinates.JointGrowth.analyticZilberPink_iff
#print axioms ZilberPink.Coordinates.JointGrowth.analyticZilberPink_iff
#check ZilberPink.Coordinates.JointGrowth.rationalPointTest_iff
#print axioms ZilberPink.Coordinates.JointGrowth.rationalPointTest_iff
#check ZilberPink.Coordinates.JointGrowth.arithmeticTest_iff
#print axioms ZilberPink.Coordinates.JointGrowth.arithmeticTest_iff
#check ZilberPink.Coordinates.JointGrowth.analyticZilberPink_iff_linear
#print axioms ZilberPink.Coordinates.JointGrowth.analyticZilberPink_iff_linear
#check ZilberPink.Coordinates.PointExcess.excess_product
#print axioms ZilberPink.Coordinates.PointExcess.excess_product
#check ZilberPink.Coordinates.PointExcess.dense_power
#print axioms ZilberPink.Coordinates.PointExcess.dense_power
#check ZilberPink.Coordinates.PointExcess.smallOnRays_of_limit
#print axioms ZilberPink.Coordinates.PointExcess.smallOnRays_of_limit
#check ZilberPink.Coordinates.PointExcess.rationalPointTest_iff
#print axioms ZilberPink.Coordinates.PointExcess.rationalPointTest_iff
#check ZilberPink.Coordinates.PointExcess.arithmeticTest_iff
#print axioms ZilberPink.Coordinates.PointExcess.arithmeticTest_iff
#check ZilberPink.Coordinates.PointExcess.rationalPointTest_iff_sqrt
#print axioms ZilberPink.Coordinates.PointExcess.rationalPointTest_iff_sqrt
#check ZilberPink.Coordinates.PointExcess.arithmeticTest_iff_directions
#print axioms ZilberPink.Coordinates.PointExcess.arithmeticTest_iff_directions
#check ZilberPink.Coordinates.PointExcess.analyticZilberPink_iff
#print axioms ZilberPink.Coordinates.PointExcess.analyticZilberPink_iff
#check ZilberPink.Coordinates.PointExcess.analyticZilberPink_iff_sqrt
#print axioms ZilberPink.Coordinates.PointExcess.analyticZilberPink_iff_sqrt
#check ZilberPink.Coordinates.PointExcess.rationalPointTest_iff_arithmetic_loss
#print axioms ZilberPink.Coordinates.PointExcess.rationalPointTest_iff_arithmetic_loss
#check ZilberPink.RiemannCover.Substitution.exists_path_correction
#print axioms ZilberPink.RiemannCover.Substitution.exists_path_correction
#check ZilberPink.RiemannCover.profiniteAction_change
#print axioms ZilberPink.RiemannCover.profiniteAction_change
#check ZilberPink.RiemannCover.finite_character_iff
#print axioms ZilberPink.RiemannCover.finite_character_iff
#check ZilberPink.EllipticDyadic.covering
#print axioms ZilberPink.EllipticDyadic.covering
#check ZilberPink.EllipticDyadic.paired
#print axioms ZilberPink.EllipticDyadic.paired
#check ZilberPink.EllipticDyadic.fourth_trace
#print axioms ZilberPink.EllipticDyadic.fourth_trace
#check ZilberPink.EllipticDyadic.finite_traceOrbit
#print axioms ZilberPink.EllipticDyadic.finite_traceOrbit
#check ZilberPink.EllipticDyadic.hodgeReturns
#print axioms ZilberPink.EllipticDyadic.hodgeReturns
#check ZilberPink.EllipticDyadic.both
#print axioms ZilberPink.EllipticDyadic.both
#check ZilberPink.EllipticDyadic.both_of_joint
#print axioms ZilberPink.EllipticDyadic.both_of_joint
#check ZilberPink.EllipticDyadic.both_of_virtual
#print axioms ZilberPink.EllipticDyadic.both_of_virtual
#check ZilberPink.RiemannCover.PlaneFunction.galois_natural
#print axioms ZilberPink.RiemannCover.PlaneFunction.galois_natural
#check ZilberPink.RiemannCover.stable_iff_finite
#print axioms ZilberPink.RiemannCover.stable_iff_finite
#check ZilberPink.RiemannCover.PlaneFunction.stable_power
#print axioms ZilberPink.RiemannCover.PlaneFunction.stable_power
#check ZilberPink.RiemannCover.PlaneFunction.stable_diagram
#print axioms ZilberPink.RiemannCover.PlaneFunction.stable_diagram
#check ZilberPink.RiemannCover.PlaneFunction.exists_paths
#print axioms ZilberPink.RiemannCover.PlaneFunction.exists_paths
#check ZilberPink.ScottMotion.omissionTest_iff_cover
#print axioms ZilberPink.ScottMotion.omissionTest_iff_cover
#check ZilberPink.ScottMotion.OmissionTest.of_polynomial
#print axioms ZilberPink.ScottMotion.OmissionTest.of_polynomial
#check ZilberPink.ScottMotion.RealSites.of_real
#print axioms ZilberPink.ScottMotion.RealSites.of_real
#check ZilberPink.ScottMotion.RealSites.normalized_target
#print axioms ZilberPink.ScottMotion.RealSites.normalized_target
#check ZilberPink.ScottMotion.RealSites.integral_iff_targets
#print axioms ZilberPink.ScottMotion.RealSites.integral_iff_targets
#check ZilberPink.ScottMotion.RealSites.integral_iff_samples
#print axioms ZilberPink.ScottMotion.RealSites.integral_iff_samples
#check ZilberPink.ScottMotion.sheet_count_le_degree
#print axioms ZilberPink.ScottMotion.sheet_count_le_degree
#check ZilberPink.ScottMotion.omitsDisks_of_pass
#print axioms ZilberPink.ScottMotion.omitsDisks_of_pass
#check ZilberPink.ScottMotion.RealSites.admissible_inversePower
#print axioms ZilberPink.ScottMotion.RealSites.admissible_inversePower
#check ZilberPink.ScottMotion.RealSites.integral_iff_rankTraces
#print axioms ZilberPink.ScottMotion.RealSites.integral_iff_rankTraces
#check ZilberPink.ScottMotion.RealSites.integral_iff_rankSamples
#print axioms ZilberPink.ScottMotion.RealSites.integral_iff_rankSamples
#check ZilberPink.ScottMotion.RealSites.analyticZilberPink_iff_rational_of_rankSamples
#print axioms ZilberPink.ScottMotion.RealSites.analyticZilberPink_iff_rational_of_rankSamples
#check ZilberPink.ScottMotion.RealSites.RankTargets.rank_lt
#print axioms ZilberPink.ScottMotion.RealSites.RankTargets.rank_lt
#check ZilberPink.ScottMotion.RealSites.finite_testedSystems
#print axioms ZilberPink.ScottMotion.RealSites.finite_testedSystems
#check ZilberPink.ScottMotion.RealSites.mem_testList
#print axioms ZilberPink.ScottMotion.RealSites.mem_testList
#check ZilberPink.ScottMotion.RealSites.integral_iff_finiteLists
#print axioms ZilberPink.ScottMotion.RealSites.integral_iff_finiteLists
#check ZilberPink.ScottMotion.RealSites.EquationChoice.degree_bound
#print axioms ZilberPink.ScottMotion.RealSites.EquationChoice.degree_bound
#check ZilberPink.ScottMotion.RealSites.EquationChoice.certificate_iff
#print axioms ZilberPink.ScottMotion.RealSites.EquationChoice.certificate_iff
#check ZilberPink.ScottMotion.RealSites.integral_iff_finiteCertificates
#print axioms ZilberPink.ScottMotion.RealSites.integral_iff_finiteCertificates
#check ZilberPink.ScottMotion.RealSites.integral_iff_irreducibleTraces
#print axioms ZilberPink.ScottMotion.RealSites.integral_iff_irreducibleTraces
#check ZilberPink.ScottMotion.RealSites.finite_primitiveSystems
#print axioms ZilberPink.ScottMotion.RealSites.finite_primitiveSystems
#check ZilberPink.ScottMotion.RealSites.mem_primitiveList
#print axioms ZilberPink.ScottMotion.RealSites.mem_primitiveList
#check ZilberPink.ScottMotion.RealSites.primitiveList_systems
#print axioms ZilberPink.ScottMotion.RealSites.primitiveList_systems
#check ZilberPink.ScottMotion.RealSites.integral_iff_primitiveSamples
#print axioms ZilberPink.ScottMotion.RealSites.integral_iff_primitiveSamples
#check ZilberPink.ScottMotion.RealSites.integral_iff_primitiveCertificates
#print axioms ZilberPink.ScottMotion.RealSites.integral_iff_primitiveCertificates
#check ZilberPink.ScottMotion.RealSites.analyticZilberPink_iff_rational_of_primitiveCertificates
#print axioms ZilberPink.ScottMotion.RealSites.analyticZilberPink_iff_rational_of_primitiveCertificates
#check ZilberPink.ScottMotion.RealSites.PoleData.Config.encode_ratio
#print axioms ZilberPink.ScottMotion.RealSites.PoleData.Config.encode_ratio
#check ZilberPink.ScottMotion.RealSites.PoleData.Config.table
#print axioms ZilberPink.ScottMotion.RealSites.PoleData.Config.table
#check ZilberPink.ScottMotion.RealSites.PoleData.Config.exists_pattern
#print axioms ZilberPink.ScottMotion.RealSites.PoleData.Config.exists_pattern
#check ZilberPink.ScottMotion.RealSites.PoleData.Pattern.integral_iff
#print axioms ZilberPink.ScottMotion.RealSites.PoleData.Pattern.integral_iff
#check ZilberPink.ScottMotion.RealSites.PoleData.exists_entry
#print axioms ZilberPink.ScottMotion.RealSites.PoleData.exists_entry
#check ZilberPink.ScottMotion.RealSites.PoleData.finite_centers
#print axioms ZilberPink.ScottMotion.RealSites.PoleData.finite_centers
#check ZilberPink.ScottMotion.RealSites.PoleData.countable_closures
#print axioms ZilberPink.ScottMotion.RealSites.PoleData.countable_closures
#check ZilberPink.ScottMotion.RealSites.PoleData.countable_cases
#print axioms ZilberPink.ScottMotion.RealSites.PoleData.countable_cases
#check ZilberPink.ScottMotion.RealSites.PoleData.Entry.transfer
#print axioms ZilberPink.ScottMotion.RealSites.PoleData.Entry.transfer
#check ZilberPink.ScottMotion.RealSites.PoleData.integral_iff_certificates
#print axioms ZilberPink.ScottMotion.RealSites.PoleData.integral_iff_certificates
#check ZilberPink.ScottMotion.RealSites.PoleData.integral_iff_oneCenter
#print axioms ZilberPink.ScottMotion.RealSites.PoleData.integral_iff_oneCenter
#check ZilberPink.ScottMotion.RealSites.PoleData.analyticZilberPink_iff_rational_of_certificates
#print axioms ZilberPink.ScottMotion.RealSites.PoleData.analyticZilberPink_iff_rational_of_certificates
#check ZilberPink.Coordinates.JointGrowth.slope_moving
#print axioms ZilberPink.Coordinates.JointGrowth.slope_moving
#check ZilberPink.Coordinates.JointGrowth.slope_pullback
#print axioms ZilberPink.Coordinates.JointGrowth.slope_pullback
#check ZilberPink.Coordinates.JointGrowth.slope_piece_moving
#print axioms ZilberPink.Coordinates.JointGrowth.slope_piece_moving
#check ZilberPink.Coordinates.JointGrowth.slope_zero_iff
#print axioms ZilberPink.Coordinates.JointGrowth.slope_zero_iff
#check ZilberPink.Coordinates.JointGrowth.adjoin_domain
#print axioms ZilberPink.Coordinates.JointGrowth.adjoin_domain
#check ZilberPink.Coordinates.JointGrowth.maximum_exact
#print axioms ZilberPink.Coordinates.JointGrowth.maximum_exact
#check ZilberPink.Coordinates.JointGrowth.width_drop_attained
#print axioms ZilberPink.Coordinates.JointGrowth.width_drop_attained
#check ZilberPink.Coordinates.JointGrowth.bound_iff
#print axioms ZilberPink.Coordinates.JointGrowth.bound_iff
#check ZilberPink.Coordinates.JointGrowth.defect_condition
#print axioms ZilberPink.Coordinates.JointGrowth.defect_condition
#check ZilberPink.Coordinates.JointGrowth.source_optimal_iff
#print axioms ZilberPink.Coordinates.JointGrowth.source_optimal_iff
#check ZilberPink.Coordinates.JointGrowth.period_optimal_iff
#print axioms ZilberPink.Coordinates.JointGrowth.period_optimal_iff
#check ZilberPink.Coordinates.JointGrowth.countable_source_optima_through
#print axioms ZilberPink.Coordinates.JointGrowth.countable_source_optima_through
#check ZilberPink.RiemannCover.PlaneFunction.exists_algebraic
#print axioms ZilberPink.RiemannCover.PlaneFunction.exists_algebraic
#check ZilberPink.RiemannCover.PlaneFunction.powers_lift
#print axioms ZilberPink.RiemannCover.PlaneFunction.powers_lift
#check ZilberPink.RiemannCover.finite_traceOrbit_pullback_iff
#print axioms ZilberPink.RiemannCover.finite_traceOrbit_pullback_iff
#check ZilberPink.RiemannCover.both_pullback_iff
#print axioms ZilberPink.RiemannCover.both_pullback_iff
#check ZilberPink.RiemannCover.threePointReturns_iff
#print axioms ZilberPink.RiemannCover.threePointReturns_iff
#check ZilberPink.RiemannCover.hodgeReturns_of_partition
#print axioms ZilberPink.RiemannCover.hodgeReturns_of_partition
#check ZilberPink.RiemannCover.exists_primitive_residual_tests
#print axioms ZilberPink.RiemannCover.exists_primitive_residual_tests
#check ZilberPink.RiemannCover.exists_threePoint_arithmetic_tests
#print axioms ZilberPink.RiemannCover.exists_threePoint_arithmetic_tests
#check ZilberPink.RiemannCover.threePoint_joint_iff
#print axioms ZilberPink.RiemannCover.threePoint_joint_iff
#check ZilberPink.RiemannCover.ThreePointReturns.curve
#print axioms ZilberPink.RiemannCover.ThreePointReturns.curve
#check ZilberPink.RiemannCover.exists_tests_by_degree
#print axioms ZilberPink.RiemannCover.exists_tests_by_degree
#print ZilberPink.Coordinates.RationalSweep.ArithmeticWitness
#print ZilberPink.Coordinates.PointWitness.LossDirections
#print ZilberPink.Coordinates.CMSweep.MovingComparison
#print ZilberPink.Coordinates.CMSweep.lostRank
#print ZilberPink.Coordinates.PointWitness.TestsSmooth
#print ZilberPink.Coordinates.PointWitness.HasWitness
#print ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.CertificateTest
#print ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.RankCertificate
#print ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.validRelations
#print ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.augmentedRank
#print ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.unframedMatrix
#print ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.unframedResponse
#print ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.jacobianMap
#print ZilberPink.ScottMotion.SeparatedSpectrum.arithmeticValues
#print ZilberPink.ScottMotion.SeparatedSpectrum.Eligible
#print ZilberPink.Fuchsian.EllipticMotion.RelativeWitness
#print ZilberPink.Fuchsian.MovingSystem.Pieces
#check ZilberPink.Coordinates.analyticZilberPink_iff_witnesses
#print axioms ZilberPink.Coordinates.analyticZilberPink_iff_witnesses
#check ZilberPink.Coordinates.analyticZilberPink_of_certificates
#print axioms ZilberPink.Coordinates.analyticZilberPink_of_certificates
#check ZilberPink.Coordinates.algebraicZilberPink_of_certificates
#print axioms ZilberPink.Coordinates.algebraicZilberPink_of_certificates
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.solvable_iff_certificate
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.solvable_iff_certificate
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.integral_iff_certificate
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.integral_iff_certificate
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.certificate_rank_two
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.certificate_rank_two
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.certificates_iff_integral
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.certificates_iff_integral
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.analyticZilberPink_iff_rational_of_certificates
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.analyticZilberPink_iff_rational_of_certificates
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.solvable_iff_derivations
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.solvable_iff_derivations
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.integral_iff_derivations
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.integral_iff_derivations
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.solvableTangents_pullback_iff
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.solvableTangents_pullback_iff
#check ZilberPink.Specialization.finite_tangent_equations
#print axioms ZilberPink.Specialization.finite_tangent_equations
#check ZilberPink.ArithmeticDerivation.basis_partial
#print axioms ZilberPink.ArithmeticDerivation.basis_partial
#check ZilberPink.ArithmeticDerivation.independent_surjective
#print axioms ZilberPink.ArithmeticDerivation.independent_surjective
#check ZilberPink.ArithmeticDerivation.range_evaluate
#print axioms ZilberPink.ArithmeticDerivation.range_evaluate
#check ZilberPink.Legendre.EllipticMotion.legendre_pair
#print axioms ZilberPink.Legendre.EllipticMotion.legendre_pair
#check ZilberPink.Legendre.EllipticMotion.column_at_value
#print axioms ZilberPink.Legendre.EllipticMotion.column_at_value
#check ZilberPink.Legendre.EllipticMotion.exists_relative
#print axioms ZilberPink.Legendre.EllipticMotion.exists_relative
#check ZilberPink.Legendre.EllipticMotion.positive
#print axioms ZilberPink.Legendre.EllipticMotion.positive
#check ZilberPink.Fuchsian.EllipticMotion.RelativeWitness.partner
#print axioms ZilberPink.Fuchsian.EllipticMotion.RelativeWitness.partner
#check ZilberPink.Fuchsian.EllipticMotion.RelativeWitness.countable_spectra
#print axioms ZilberPink.Fuchsian.EllipticMotion.RelativeWitness.countable_spectra
#check ZilberPink.Fuchsian.EllipticMotion.det_square
#print axioms ZilberPink.Fuchsian.EllipticMotion.det_square
#check ZilberPink.Fuchsian.EllipticMotion.countable_fiber
#print axioms ZilberPink.Fuchsian.EllipticMotion.countable_fiber
#check ZilberPink.Fuchsian.EllipticMotion.of_period_zero
#print axioms ZilberPink.Fuchsian.EllipticMotion.of_period_zero
#check ZilberPink.Fuchsian.EllipticMotion.omits_iff_moving
#print axioms ZilberPink.Fuchsian.EllipticMotion.omits_iff_moving
#check ZilberPink.Fuchsian.EllipticMotion.of_rank_le_two
#print axioms ZilberPink.Fuchsian.EllipticMotion.of_rank_le_two
#check ZilberPink.Fuchsian.EllipticMotion.integral_spectra
#print axioms ZilberPink.Fuchsian.EllipticMotion.integral_spectra
#check ZilberPink.Fuchsian.EllipticMotion.realization
#print axioms ZilberPink.Fuchsian.EllipticMotion.realization
#check ZilberPink.Fuchsian.EllipticMotion.realization_of_omission
#print axioms ZilberPink.Fuchsian.EllipticMotion.realization_of_omission
#check ZilberPink.Fuchsian.MovingSystem.mem_closure
#print axioms ZilberPink.Fuchsian.MovingSystem.mem_closure
#check ZilberPink.Fuchsian.MovingSystem.pieces
#print axioms ZilberPink.Fuchsian.MovingSystem.pieces
#check ZilberPink.Fuchsian.MovingSystem.power_fg
#print axioms ZilberPink.Fuchsian.MovingSystem.power_fg
#check ZilberPink.Fuchsian.MovingSystem.countable_values
#print axioms ZilberPink.Fuchsian.MovingSystem.countable_values
#check ZilberPink.Fuchsian.MovingSystem.of_joint_power
#print axioms ZilberPink.Fuchsian.MovingSystem.of_joint_power
#check ZilberPink.Fuchsian.MovingSystem.of_joint_restriction
#print axioms ZilberPink.Fuchsian.MovingSystem.of_joint_restriction
#check ZilberPink.Fuchsian.MovingSystem.of_virtual_tensor
#print axioms ZilberPink.Fuchsian.MovingSystem.of_virtual_tensor
#check ZilberPink.Fuchsian.MovingSystem.of_rank_two_family
#print axioms ZilberPink.Fuchsian.MovingSystem.of_rank_two_family
#check ZilberPink.Fuchsian.MovingSystem.realization_of_rank_two_tensor
#print axioms ZilberPink.Fuchsian.MovingSystem.realization_of_rank_two_tensor
#check ZilberPink.ScottMotion.omitsDisks_pullback_iff
#print axioms ZilberPink.ScottMotion.omitsDisks_pullback_iff
#check ZilberPink.ScottMotion.integralSpectra_pullback_iff
#print axioms ZilberPink.ScottMotion.integralSpectra_pullback_iff
#check ZilberPink.ScottMotion.OmissionTest.of_nonconstant
#print axioms ZilberPink.ScottMotion.OmissionTest.of_nonconstant
#check ZilberPink.Coordinates.ProjectiveModel.CoverProjection.Arithmetic.project_act
#print axioms ZilberPink.Coordinates.ProjectiveModel.CoverProjection.Arithmetic.project_act
#check ZilberPink.Coordinates.RationalSweep.EmbeddedThrough.bound
#print axioms ZilberPink.Coordinates.RationalSweep.EmbeddedThrough.bound
#check ZilberPink.Coordinates.RationalSweep.arithmeticTest_iff_competitors
#print axioms ZilberPink.Coordinates.RationalSweep.arithmeticTest_iff_competitors
#check ZilberPink.Coordinates.RationalSweep.ArithmeticTest.finite_arithmetic_optima
#print axioms ZilberPink.Coordinates.RationalSweep.ArithmeticTest.finite_arithmetic_optima
#check ZilberPink.Coordinates.RationalSweep.ArithmeticTest.finite_of_few_specials
#print axioms ZilberPink.Coordinates.RationalSweep.ArithmeticTest.finite_of_few_specials
#check ZilberPink.Coordinates.RationalSweep.rationalPointTest_iff_loss
#print axioms ZilberPink.Coordinates.RationalSweep.rationalPointTest_iff_loss
#check ZilberPink.Coordinates.RationalSweep.rationalPointTest_iff
#print axioms ZilberPink.Coordinates.RationalSweep.rationalPointTest_iff
#check ZilberPink.Coordinates.PointWitness.generic_iff
#print axioms ZilberPink.Coordinates.PointWitness.generic_iff
#check ZilberPink.Coordinates.PointWitness.nonDenseIn
#print axioms ZilberPink.Coordinates.PointWitness.nonDenseIn
#check ZilberPink.Coordinates.PointWitness.rationalPointTest_iff
#print axioms ZilberPink.Coordinates.PointWitness.rationalPointTest_iff
#check ZilberPink.Coordinates.PointWitness.finite_isolated
#print axioms ZilberPink.Coordinates.PointWitness.finite_isolated
#check ZilberPink.Coordinates.PointWitness.finite_iff_isolation
#print axioms ZilberPink.Coordinates.PointWitness.finite_iff_isolation
#check ZilberPink.Coordinates.PointWitness.rationalPointTest_iff_isolation
#print axioms ZilberPink.Coordinates.PointWitness.rationalPointTest_iff_isolation
#check ZilberPink.Coordinates.PointWitness.persistent_iff
#print axioms ZilberPink.Coordinates.PointWitness.persistent_iff
#check ZilberPink.Coordinates.PointWitness.rationalPointTest_iff_directions
#print axioms ZilberPink.Coordinates.PointWitness.rationalPointTest_iff_directions
#check ZilberPink.BraidTwist.arithmetic
#print axioms ZilberPink.BraidTwist.arithmetic
#check ZilberPink.BraidTwist.travel_outer
#print axioms ZilberPink.BraidTwist.travel_outer
#check ZilberPink.BraidTwist.travel_circle
#print axioms ZilberPink.BraidTwist.travel_circle
#check ZilberPink.BraidTwist.isSlide
#print axioms ZilberPink.BraidTwist.isSlide
#check ZilberPink.BraidTwist.small_moved
#print axioms ZilberPink.BraidTwist.small_moved
#check ZilberPink.BraidTwist.trace_twist
#print axioms ZilberPink.BraidTwist.trace_twist
#check ZilberPink.BraidTwist.infinite_traces
#print axioms ZilberPink.BraidTwist.infinite_traces
#check ZilberPink.BraidTwist.comparison
#print axioms ZilberPink.BraidTwist.comparison
#check ZilberPink.BraidTwist.characters_countably_infinite
#print axioms ZilberPink.BraidTwist.characters_countably_infinite
#check ZilberPink.BraidTwist.exceptional_tuple
#print axioms ZilberPink.BraidTwist.exceptional_tuple
#check ZilberPink.BraidTwist.counterexample
#print axioms ZilberPink.BraidTwist.counterexample
#check ZilberPink.ProjectiveBranches.Agrees.of_comp
#print axioms ZilberPink.ProjectiveBranches.Agrees.of_comp
#check ZilberPink.ProjectiveBranches.exists_basis
#print axioms ZilberPink.ProjectiveBranches.exists_basis
#check ZilberPink.ProjectiveBranches.Patch.countable_extensions
#print axioms ZilberPink.ProjectiveBranches.Patch.countable_extensions
#check ZilberPink.ProjectiveBranches.countable_branches
#print axioms ZilberPink.ProjectiveBranches.countable_branches
#check ZilberPink.ProjectiveBranches.countable_in_coordinates
#print axioms ZilberPink.ProjectiveBranches.countable_in_coordinates
#check ZilberPink.ProjectiveBranches.fundamental_branches
#print axioms ZilberPink.ProjectiveBranches.fundamental_branches
#check ZilberPink.ProjectiveBranches.countable_returns
#print axioms ZilberPink.ProjectiveBranches.countable_returns
#check ZilberPink.Coordinates.PointSeparator.rational_stabilizer
#print axioms ZilberPink.Coordinates.PointSeparator.rational_stabilizer
#check ZilberPink.Coordinates.PointSeparator.nonDense
#print axioms ZilberPink.Coordinates.PointSeparator.nonDense
#check ZilberPink.Coordinates.PointSeparator.separator_iff_hodgeVector
#print axioms ZilberPink.Coordinates.PointSeparator.separator_iff_hodgeVector
#check ZilberPink.Coordinates.PointSeparator.integral_equations
#print axioms ZilberPink.Coordinates.PointSeparator.integral_equations
#check ZilberPink.Coordinates.PointSeparator.arithmeticHeights_iff
#print axioms ZilberPink.Coordinates.PointSeparator.arithmeticHeights_iff
#check ZilberPink.Coordinates.PointSeparator.rationalPointTest_iff
#print axioms ZilberPink.Coordinates.PointSeparator.rationalPointTest_iff
#check ZilberPink.Coordinates.CMSweep.sweep
#print axioms ZilberPink.Coordinates.CMSweep.sweep
#check ZilberPink.Coordinates.CMSweep.arithmeticPointBound_iff
#print axioms ZilberPink.Coordinates.CMSweep.arithmeticPointBound_iff
#check ZilberPink.Coordinates.CMSweep.arithmeticPointBound_iff_competitors
#print axioms ZilberPink.Coordinates.CMSweep.arithmeticPointBound_iff_competitors
#check ZilberPink.Coordinates.CMSweep.ArithmeticPointBound.finite_arithmetic_optima
#print axioms ZilberPink.Coordinates.CMSweep.ArithmeticPointBound.finite_arithmetic_optima
#check ZilberPink.Coordinates.CMSweep.special_of_loss
#print axioms ZilberPink.Coordinates.CMSweep.special_of_loss
#check ZilberPink.Coordinates.CMSweep.ArithmeticPointBound.finite_of_few_specials
#print axioms ZilberPink.Coordinates.CMSweep.ArithmeticPointBound.finite_of_few_specials
#check ZilberPink.Coordinates.CMSweep.rationalPointTest_iff_transfer
#print axioms ZilberPink.Coordinates.CMSweep.rationalPointTest_iff_transfer
#check ZilberPink.Coordinates.CMSweep.rationalPointTest_iff_loss
#print axioms ZilberPink.Coordinates.CMSweep.rationalPointTest_iff_loss
#check ZilberPink.Coordinates.CMSweep.rationalPointTest_iff_height
#print axioms ZilberPink.Coordinates.CMSweep.rationalPointTest_iff_height
#check ZilberPink.Separation.height_rename
#print axioms ZilberPink.Separation.height_rename
#check ZilberPink.Separation.SeparatedOn.coordinates
#print axioms ZilberPink.Separation.SeparatedOn.coordinates
#check ZilberPink.Separation.SeparatedOn.arc_ae
#print axioms ZilberPink.Separation.SeparatedOn.arc_ae
#check ZilberPink.Separation.SeparatedOn.power_fills_interval
#print axioms ZilberPink.Separation.SeparatedOn.power_fills_interval
#check ZilberPink.ScottMotion.SeparatedSpectrum.exists_separated
#print axioms ZilberPink.ScottMotion.SeparatedSpectrum.exists_separated
#check ZilberPink.ScottMotion.SeparatedSpectrum.Eligible.ordered
#print axioms ZilberPink.ScottMotion.SeparatedSpectrum.Eligible.ordered
#check ZilberPink.ScottMotion.SeparatedSpectrum.Eligible.reading_integral
#print axioms ZilberPink.ScottMotion.SeparatedSpectrum.Eligible.reading_integral
#check ZilberPink.ScottMotion.SeparatedSpectrum.LocalOmission.constant
#print axioms ZilberPink.ScottMotion.SeparatedSpectrum.LocalOmission.constant
#check ZilberPink.ScottMotion.SeparatedSpectrum.OneSided.constant
#print axioms ZilberPink.ScottMotion.SeparatedSpectrum.OneSided.constant
#check ZilberPink.ScottMotion.SeparatedSpectrum.LocalTest.integral
#print axioms ZilberPink.ScottMotion.SeparatedSpectrum.LocalTest.integral
#check ZilberPink.ScottMotion.SeparatedSpectrum.integral_iff_separated
#print axioms ZilberPink.ScottMotion.SeparatedSpectrum.integral_iff_separated
#check ZilberPink.ScottMotion.SeparatedSpectrum.integral_iff_punctures
#print axioms ZilberPink.ScottMotion.SeparatedSpectrum.integral_iff_punctures
#check ZilberPink.ScottMotion.SeparatedSpectrum.integral_iff_local
#print axioms ZilberPink.ScottMotion.SeparatedSpectrum.integral_iff_local
#check ZilberPink.ScottMotion.SeparatedSpectrum.integral_iff_real
#print axioms ZilberPink.ScottMotion.SeparatedSpectrum.integral_iff_real
#check ZilberPink.ScottMotion.SeparatedSpectrum.integral_iff_interval
#print axioms ZilberPink.ScottMotion.SeparatedSpectrum.integral_iff_interval
#check ZilberPink.ScottMotion.SeparatedSpectrum.integral_iff_algebraic_interval
#print axioms ZilberPink.ScottMotion.SeparatedSpectrum.integral_iff_algebraic_interval
#check ZilberPink.ScottMotion.SeparatedSpectrum.analyticZilberPink_iff_rational_of_interval
#print axioms ZilberPink.ScottMotion.SeparatedSpectrum.analyticZilberPink_iff_rational_of_interval
#check ZilberPink.ScottMotion.SeparatedSpectrum.integral_iff_tangent
#print axioms ZilberPink.ScottMotion.SeparatedSpectrum.integral_iff_tangent
#check ZilberPink.ScottMotion.SeparatedSpectrum.Eligible.bare
#print axioms ZilberPink.ScottMotion.SeparatedSpectrum.Eligible.bare
#check ZilberPink.ScottMotion.SeparatedSpectrum.representatives_subset
#print axioms ZilberPink.ScottMotion.SeparatedSpectrum.representatives_subset
#check ZilberPink.ScottMotion.SeparatedSpectrum.integral_iff_finite
#print axioms ZilberPink.ScottMotion.SeparatedSpectrum.integral_iff_finite
#check ZilberPink.ScottMotion.SeparatedSpectrum.analyticZilberPink_iff_rational_of_finite
#print axioms ZilberPink.ScottMotion.SeparatedSpectrum.analyticZilberPink_iff_rational_of_finite
#check ZilberPink.ScottMotion.SeparatedSpectrum.integral_iff_algebraic_samples
#print axioms ZilberPink.ScottMotion.SeparatedSpectrum.integral_iff_algebraic_samples
#check ZilberPink.ScottMotion.SeparatedSpectrum.samples_iff_integral
#print axioms ZilberPink.ScottMotion.SeparatedSpectrum.samples_iff_integral
#check ZilberPink.ScottMotion.SeparatedSpectrum.hasRealSamples_iff
#print axioms ZilberPink.ScottMotion.SeparatedSpectrum.hasRealSamples_iff
#check ZilberPink.ScottMotion.SeparatedSpectrum.integral_iff_samples
#print axioms ZilberPink.ScottMotion.SeparatedSpectrum.integral_iff_samples
#check ZilberPink.ScottMotion.SeparatedSpectrum.analyticZilberPink_iff_rational_of_samples
#print axioms ZilberPink.ScottMotion.SeparatedSpectrum.analyticZilberPink_iff_rational_of_samples
#check ZilberPink.ScottMotion.SeparatedSpectrum.countable_arithmeticValues
#print axioms ZilberPink.ScottMotion.SeparatedSpectrum.countable_arithmeticValues
#check ZilberPink.ScottMotion.SeparatedSpectrum.integral_of_omission
#print axioms ZilberPink.ScottMotion.SeparatedSpectrum.integral_of_omission
#check ZilberPink.ScottMotion.SeparatedSpectrum.integral_iff_arithmeticValues_real
#print axioms ZilberPink.ScottMotion.SeparatedSpectrum.integral_iff_arithmeticValues_real
#check ZilberPink.ScottMotion.SeparatedSpectrum.integral_iff_arithmeticValues
#print axioms ZilberPink.ScottMotion.SeparatedSpectrum.integral_iff_arithmeticValues
#check ZilberPink.ScottMotion.SeparatedSpectrum.analyticZilberPink_iff_rational_of_real
#print axioms ZilberPink.ScottMotion.SeparatedSpectrum.analyticZilberPink_iff_rational_of_real
#check ZilberPink.Coordinates.WeightedVariation.exists_axis_on
#print axioms ZilberPink.Coordinates.WeightedVariation.exists_axis_on
#check ZilberPink.Coordinates.Variation.MonodromySplit.exists_samples_on
#print axioms ZilberPink.Coordinates.Variation.MonodromySplit.exists_samples_on
#check ZilberPink.Coordinates.ArithmeticSamples.exists_arithmetic_samples
#print axioms ZilberPink.Coordinates.ArithmeticSamples.exists_arithmetic_samples
#check ZilberPink.Coordinates.ArithmeticSamples.arithmeticTest_iff
#print axioms ZilberPink.Coordinates.ArithmeticSamples.arithmeticTest_iff
#check ZilberPink.Coordinates.ArithmeticSamples.rationalPointTest_iff
#print axioms ZilberPink.Coordinates.ArithmeticSamples.rationalPointTest_iff
#print ZilberPink.ScottMotion.PreservesSpectrum
#print ZilberPink.ScottMotion.IntegralMotion
#print ZilberPink.ScottMotion.IntegralSpectra
#print ZilberPink.ScottMotion.OmissionTest
#print ZilberPink.ScottMotion.PhysicallyRigid
#print ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Exceptional.RealizesNearby
#print ZilberPink.Coordinates.TubeModel.IntegralConjugateTraces
#print ZilberPink.Coordinates.TubeModel.NormalizedTraceTest
#print ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.LiftsVelocities
#print ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.PolynomialVelocities
#print ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.SolvableTangents
#print ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.InfinitesimalTest
#check ZilberPink.Coordinates.TubeModel.exceptional_iff_entry
#print axioms ZilberPink.Coordinates.TubeModel.exceptional_iff_entry
#check ZilberPink.Coordinates.TubeModel.exceptional_singleton
#print axioms ZilberPink.Coordinates.TubeModel.exceptional_singleton
#check ZilberPink.Coordinates.TubeModel.isolatedPoles_iff_singletons
#print axioms ZilberPink.Coordinates.TubeModel.isolatedPoles_iff_singletons
#check ZilberPink.Coordinates.TubeModel.isolatedPoles_iff_rank_one
#print axioms ZilberPink.Coordinates.TubeModel.isolatedPoles_iff_rank_one
#check ZilberPink.Coordinates.TubeModel.exceptional_of_entry
#print axioms ZilberPink.Coordinates.TubeModel.exceptional_of_entry
#check ZilberPink.Coordinates.TubeModel.dimension_of_exceptionalTuple
#print axioms ZilberPink.Coordinates.TubeModel.dimension_of_exceptionalTuple
#check ZilberPink.Coordinates.TubeModel.not_exceptional_of_omissions
#print axioms ZilberPink.Coordinates.TubeModel.not_exceptional_of_omissions
#check ZilberPink.Coordinates.TubeModel.realizesNearby_of_nonexceptional
#print axioms ZilberPink.Coordinates.TubeModel.realizesNearby_of_nonexceptional
#check ZilberPink.Coordinates.TubeModel.omissions_of_nonexceptional
#print axioms ZilberPink.Coordinates.TubeModel.omissions_of_nonexceptional
#check ZilberPink.Coordinates.TubeModel.traceTest_iff_no_exceptional
#print axioms ZilberPink.Coordinates.TubeModel.traceTest_iff_no_exceptional
#check ZilberPink.Coordinates.TubeModel.traceTest_iff_all
#print axioms ZilberPink.Coordinates.TubeModel.traceTest_iff_all
#check ZilberPink.Coordinates.TubeModel.ExceptionalTraceTest.isolatedPoles
#print axioms ZilberPink.Coordinates.TubeModel.ExceptionalTraceTest.isolatedPoles
#check ZilberPink.Coordinates.TubeModel.traceTest_iff_integral
#print axioms ZilberPink.Coordinates.TubeModel.traceTest_iff_integral
#check ZilberPink.Coordinates.TubeModel.analyticZilberPink_iff_rational_of_integral_traces
#print axioms ZilberPink.Coordinates.TubeModel.analyticZilberPink_iff_rational_of_integral_traces
#check ZilberPink.ScottMotion.omitsDisks_iff_integral
#print axioms ZilberPink.ScottMotion.omitsDisks_iff_integral
#check ZilberPink.ScottMotion.omitsDisks_iff_spectrum
#print axioms ZilberPink.ScottMotion.omitsDisks_iff_spectrum
#check ZilberPink.ScottMotion.omitsDisks_iff_countable
#print axioms ZilberPink.ScottMotion.omitsDisks_iff_countable
#check ZilberPink.ScottMotion.omitsDisks_iff_aligned
#print axioms ZilberPink.ScottMotion.omitsDisks_iff_aligned
#check ZilberPink.ScottMotion.arithmetic_iff_omissions
#print axioms ZilberPink.ScottMotion.arithmetic_iff_omissions
#check ZilberPink.ScottMotion.aligned_spectrum_near
#print axioms ZilberPink.ScottMotion.aligned_spectrum_near
#check ZilberPink.ScottMotion.spectrum_orbit_of_near
#print axioms ZilberPink.ScottMotion.spectrum_orbit_of_near
#check ZilberPink.ScottMotion.spectrum_orbit
#print axioms ZilberPink.ScottMotion.spectrum_orbit
#check ZilberPink.ScottMotion.specialized_frame
#print axioms ZilberPink.ScottMotion.specialized_frame
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.IsolationTransfer.lift_equations
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.IsolationTransfer.lift_equations
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.IsolationTransfer.lift_integral
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.IsolationTransfer.lift_integral
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.IsolationTransfer.fixed_near
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.IsolationTransfer.fixed_near
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.HodgeChart.rank_of_aligns
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.HodgeChart.rank_of_aligns
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.HodgeChart.recovered_spectrum
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.HodgeChart.recovered_spectrum
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.HodgeChart.omissions_of_integral
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.HodgeChart.omissions_of_integral
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Exceptional.dimension_of_low
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Exceptional.dimension_of_low
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Exceptional.isolated_entry_of_rank
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Exceptional.isolated_entry_of_rank
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Exceptional.realizesNearby_of_rank
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Exceptional.realizesNearby_of_rank
#check ZilberPink.Legendre.RealCM.imaginary_bound
#print axioms ZilberPink.Legendre.RealCM.imaginary_bound
#check ZilberPink.Legendre.RealCM.direction_of_infinite
#print axioms ZilberPink.Legendre.RealCM.direction_of_infinite
#check ZilberPink.Legendre.RealCM.finite_singular_even_sum
#print axioms ZilberPink.Legendre.RealCM.finite_singular_even_sum
#check ZilberPink.Legendre.RealCM.real_common_zero_of_infinite
#print axioms ZilberPink.Legendre.RealCM.real_common_zero_of_infinite
#check ZilberPink.Legendre.RealCM.finite_singular_of_leading
#print axioms ZilberPink.Legendre.RealCM.finite_singular_of_leading
#check ZilberPink.Legendre.Factors.Parameters.optima_of_small_defect
#print axioms ZilberPink.Legendre.Factors.Parameters.optima_of_small_defect
#check ZilberPink.Legendre.RealCM.finite_optima_even_sum
#print axioms ZilberPink.Legendre.RealCM.finite_optima_even_sum
#check ZilberPink.Legendre.RealCM.finite_optima_of_leading
#print axioms ZilberPink.Legendre.RealCM.finite_optima_of_leading
#check ZilberPink.Legendre.RealCM.hypersurface_of_rational_leading
#print axioms ZilberPink.Legendre.RealCM.hypersurface_of_rational_leading
#check ZilberPink.Legendre.DisjointCusp.degree_of_product
#print axioms ZilberPink.Legendre.DisjointCusp.degree_of_product
#check ZilberPink.Legendre.DisjointCusp.degree_of_curves
#print axioms ZilberPink.Legendre.DisjointCusp.degree_of_curves
#check ZilberPink.Legendre.DisjointCusp.exists_witness
#print axioms ZilberPink.Legendre.DisjointCusp.exists_witness
#check ZilberPink.Legendre.DisjointCusp.ordinary_finite_divisors
#print axioms ZilberPink.Legendre.DisjointCusp.ordinary_finite_divisors
#check ZilberPink.Legendre.DisjointCusp.ordinary_finite_curve
#print axioms ZilberPink.Legendre.DisjointCusp.ordinary_finite_curve
#check ZilberPink.Legendre.DisjointCusp.finite_curve_of_large_projections
#print axioms ZilberPink.Legendre.DisjointCusp.finite_curve_of_large_projections
#check ZilberPink.Legendre.DisjointCusp.curveFiniteness_iff
#print axioms ZilberPink.Legendre.DisjointCusp.curveFiniteness_iff
#check ZilberPink.Legendre.DisjointCusp.zilberPink_of_large_envelope
#print axioms ZilberPink.Legendre.DisjointCusp.zilberPink_of_large_envelope
#check ZilberPink.Legendre.DisjointCusp.system_zilberPink
#print axioms ZilberPink.Legendre.DisjointCusp.system_zilberPink
#check ZilberPink.AffineTest.Test.uniform_line_fibers
#print axioms ZilberPink.AffineTest.Test.uniform_line_fibers
#check ZilberPink.AdjointMotion.inner_of_moments
#print axioms ZilberPink.AdjointMotion.inner_of_moments
#check ZilberPink.AdjointMotion.original_algebraic
#print axioms ZilberPink.AdjointMotion.original_algebraic
#check ZilberPink.AdjointMotion.moving_algebraic
#print axioms ZilberPink.AdjointMotion.moving_algebraic
#check ZilberPink.AdjointMotion.finite_original
#print axioms ZilberPink.AdjointMotion.finite_original
#check ZilberPink.AdjointMotion.finite_moving
#print axioms ZilberPink.AdjointMotion.finite_moving
#check ZilberPink.AdjointMotion.moved_paired
#print axioms ZilberPink.AdjointMotion.moved_paired
#check ZilberPink.AdjointMotion.countable_characters_iff
#print axioms ZilberPink.AdjointMotion.countable_characters_iff
#check ZilberPink.AdjointMotion.finiteCharacters_iff
#print axioms ZilberPink.AdjointMotion.finiteCharacters_iff
#check ZilberPink.AdjointMotion.algebraicMotion_iff
#print axioms ZilberPink.AdjointMotion.algebraicMotion_iff
#check ZilberPink.AdjointMotion.countableMotion_iff
#print axioms ZilberPink.AdjointMotion.countableMotion_iff
#check ZilberPink.AdjointMotion.countableTraces_iff
#print axioms ZilberPink.AdjointMotion.countableTraces_iff
#check ZilberPink.ArithmeticDerivation.logMatrix_mem
#print axioms ZilberPink.ArithmeticDerivation.logMatrix_mem
#check ZilberPink.Fuchsian.Retract.horizontal_moving_acted
#print axioms ZilberPink.Fuchsian.Retract.horizontal_moving_acted
#check ZilberPink.ScottLog.log_acts
#print axioms ZilberPink.ScottLog.log_acts
#check ZilberPink.ScottLog.log_acts_value
#print axioms ZilberPink.ScottLog.log_acts_value
#check ZilberPink.ScottLog.algebraic_trace
#print axioms ZilberPink.ScottLog.algebraic_trace
#check ZilberPink.ScottLog.turn_flat
#print axioms ZilberPink.ScottLog.turn_flat
#check ZilberPink.ScottLog.moved_acts
#print axioms ZilberPink.ScottLog.moved_acts
#check ZilberPink.ScottLog.criterion_of_split
#print axioms ZilberPink.ScottLog.criterion_of_split
#check ZilberPink.ScottLog.criterion
#print axioms ZilberPink.ScottLog.criterion
#check ZilberPink.ScalarOrbit.finite_iff_cyclic
#print axioms ZilberPink.ScalarOrbit.finite_iff_cyclic
#check ZilberPink.MeridianOrbit.finite_of_reorders
#print axioms ZilberPink.MeridianOrbit.finite_of_reorders
#check ZilberPink.CharacterSlide.Stage.near
#print axioms ZilberPink.CharacterSlide.Stage.near
#check ZilberPink.CharacterSlide.continuation
#print axioms ZilberPink.CharacterSlide.continuation
#check ZilberPink.CharacterSlide.exists_slide_of_countable
#print axioms ZilberPink.CharacterSlide.exists_slide_of_countable
#check ZilberPink.CharacterSlide.conjugateOrbit_eq
#print axioms ZilberPink.CharacterSlide.conjugateOrbit_eq
#check ZilberPink.CharacterSlide.characters_eq
#print axioms ZilberPink.CharacterSlide.characters_eq
#check ZilberPink.CharacterSlide.countable_iff_matches
#print axioms ZilberPink.CharacterSlide.countable_iff_matches
#check ZilberPink.CharacterSlide.algebraic_iff_matches
#print axioms ZilberPink.CharacterSlide.algebraic_iff_matches
#check ZilberPink.CharacterSlide.aligned_iff_matches
#print axioms ZilberPink.CharacterSlide.aligned_iff_matches
#check ZilberPink.CharacterSlide.omitsDisks_iff_matches
#print axioms ZilberPink.CharacterSlide.omitsDisks_iff_matches
#check ZilberPink.CharacterSlide.matches_iff_moving
#print axioms ZilberPink.CharacterSlide.matches_iff_moving
#check ZilberPink.CharacterSlide.all_characters_iff_cyclic
#print axioms ZilberPink.CharacterSlide.all_characters_iff_cyclic
#check ZilberPink.CharacterSlide.criteria
#print axioms ZilberPink.CharacterSlide.criteria
#check ZilberPink.CharacterSlide.character_bound
#print axioms ZilberPink.CharacterSlide.character_bound
#check ZilberPink.CharacterSlide.characters_of_physical
#print axioms ZilberPink.CharacterSlide.characters_of_physical
#check ZilberPink.CharacterSlide.arithmetic_iff_matches
#print axioms ZilberPink.CharacterSlide.arithmetic_iff_matches
#check ZilberPink.CharacterSlide.finite_of_lieCodim
#print axioms ZilberPink.CharacterSlide.finite_of_lieCodim
#check ZilberPink.CharacterSlide.finite_characters_of_lieCodim
#print axioms ZilberPink.CharacterSlide.finite_characters_of_lieCodim
#check ZilberPink.CharacterSlide.realizes_slide
#print axioms ZilberPink.CharacterSlide.realizes_slide
#check ZilberPink.CharacterSlide.lift_in_family
#print axioms ZilberPink.CharacterSlide.lift_in_family
#check ZilberPink.CharacterSlide.cyclic_iff_lift
#print axioms ZilberPink.CharacterSlide.cyclic_iff_lift
#check ZilberPink.CharacterSlide.characters_iff_lift
#print axioms ZilberPink.CharacterSlide.characters_iff_lift
#check ZilberPink.CharacterSlide.generic_cyclic
#print axioms ZilberPink.CharacterSlide.generic_cyclic
#check ZilberPink.CharacterSlide.markSlide_of_two
#print axioms ZilberPink.CharacterSlide.markSlide_of_two
#check ZilberPink.CharacterSlide.singleton_iff_countable
#print axioms ZilberPink.CharacterSlide.singleton_iff_countable
#check ZilberPink.CharacterSlide.omissions_iff_matches
#print axioms ZilberPink.CharacterSlide.omissions_iff_matches
#check ZilberPink.CharacterSlide.omissions_iff_finite
#print axioms ZilberPink.CharacterSlide.omissions_iff_finite
#check ZilberPink.CharacterSlide.threePoint_iff_singleton
#print axioms ZilberPink.CharacterSlide.threePoint_iff_singleton
#check ZilberPink.ScottMotion.physicallyRigid_of_index
#print axioms ZilberPink.ScottMotion.physicallyRigid_of_index
#check ZilberPink.ScottMotion.motionAligns_of_short
#print axioms ZilberPink.ScottMotion.motionAligns_of_short
#check ZilberPink.ScottMotion.PhysicallyRigid.algebraic
#print axioms ZilberPink.ScottMotion.PhysicallyRigid.algebraic
#check ZilberPink.ScottMotion.PhysicallyRigid.persistent
#print axioms ZilberPink.ScottMotion.PhysicallyRigid.persistent
#check ZilberPink.ScottMotion.realization_of_rigidity
#print axioms ZilberPink.ScottMotion.realization_of_rigidity
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.MotionAligns.algebraic
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.MotionAligns.algebraic
#check ZilberPink.ScottMotion.moved_intertwines
#print axioms ZilberPink.ScottMotion.moved_intertwines
#check ZilberPink.ScottMotion.moved_eq
#print axioms ZilberPink.ScottMotion.moved_eq
#check ZilberPink.ScottMotion.movingValues_eq_of_traces
#print axioms ZilberPink.ScottMotion.movingValues_eq_of_traces
#check ZilberPink.ScottMotion.exists_boundedModel
#print axioms ZilberPink.ScottMotion.exists_boundedModel
#check ZilberPink.ScottMotion.finite_readings
#print axioms ZilberPink.ScottMotion.finite_readings
#check ZilberPink.ScottMotion.MarkSlide.readings
#print axioms ZilberPink.ScottMotion.MarkSlide.readings
#check ZilberPink.ScottMotion.exists_markSlide
#print axioms ZilberPink.ScottMotion.exists_markSlide
#check ZilberPink.ScottMotion.omitsDisks_iff_at
#print axioms ZilberPink.ScottMotion.omitsDisks_iff_at
#check ZilberPink.ScottMotion.countableTraces_iff_at
#print axioms ZilberPink.ScottMotion.countableTraces_iff_at
#check ZilberPink.Coordinates.Variation.MonodromySplit.equalLoopTraces_change
#print axioms ZilberPink.Coordinates.Variation.MonodromySplit.equalLoopTraces_change
#check ZilberPink.ScottMotion.OmissionTest.realization
#print axioms ZilberPink.ScottMotion.OmissionTest.realization
#check ZilberPink.ScottMotion.omissionTest_iff
#print axioms ZilberPink.ScottMotion.omissionTest_iff
#check ZilberPink.Coordinates.TubeModel.exceptionalTraceTest_iff_boundedDegree
#print axioms ZilberPink.Coordinates.TubeModel.exceptionalTraceTest_iff_boundedDegree
#check ZilberPink.Coordinates.TubeModel.analyticZilberPink_iff_rational_of_boundedDegree
#print axioms ZilberPink.Coordinates.TubeModel.analyticZilberPink_iff_rational_of_boundedDegree
#check ZilberPink.ScottMotion.omitsDisks_iff_spectra
#print axioms ZilberPink.ScottMotion.omitsDisks_iff_spectra
#check ZilberPink.ScottMotion.AffineSites.omitsDisks_iff
#print axioms ZilberPink.ScottMotion.AffineSites.omitsDisks_iff
#check ZilberPink.ScottMotion.omissionTest_iff_all
#print axioms ZilberPink.ScottMotion.omissionTest_iff_all
#check ZilberPink.ScottMotion.AffineSites.omissionTest_iff
#print axioms ZilberPink.ScottMotion.AffineSites.omissionTest_iff
#check ZilberPink.ScottMotion.omissionTest_of_card_le_one
#print axioms ZilberPink.ScottMotion.omissionTest_of_card_le_one
#check ZilberPink.ScottMotion.omissionTest_iff_threePoint
#print axioms ZilberPink.ScottMotion.omissionTest_iff_threePoint
#check ZilberPink.ScottMotion.all_omissions_iff_threePoint_and_normalized
#print axioms ZilberPink.ScottMotion.all_omissions_iff_threePoint_and_normalized
#check ZilberPink.Coordinates.TubeModel.analyticZilberPink_iff_rational_of_allPairs
#print axioms ZilberPink.Coordinates.TubeModel.analyticZilberPink_iff_rational_of_allPairs
#check ZilberPink.ScottMotion.Restriction.omitsDisks_iff
#print axioms ZilberPink.ScottMotion.Restriction.omitsDisks_iff
#check ZilberPink.ScottMotion.OmissionTest.restrict
#print axioms ZilberPink.ScottMotion.OmissionTest.restrict
#check ZilberPink.Coordinates.TubeModel.universal_of_exceptional
#print axioms ZilberPink.Coordinates.TubeModel.universal_of_exceptional
#check ZilberPink.Coordinates.TubeModel.exceptionalTraceTest_iff_normalized
#print axioms ZilberPink.Coordinates.TubeModel.exceptionalTraceTest_iff_normalized
#check ZilberPink.Coordinates.TubeModel.exceptionalTraceTest_iff_rank_ge_two
#print axioms ZilberPink.Coordinates.TubeModel.exceptionalTraceTest_iff_rank_ge_two
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.projected_relationTangent
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.projected_relationTangent
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.polynomials_iff_solvable
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.polynomials_iff_solvable
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.omissions_iff_solvable_of_adapted
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.omissions_iff_solvable_of_adapted
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.integralSpectra_iff_solvable
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.integralSpectra_iff_solvable
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.infinitesimalTest_iff_integral
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.infinitesimalTest_iff_integral
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.analyticZilberPink_iff_rational_of_infinitesimal
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.analyticZilberPink_iff_rational_of_infinitesimal
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.HodgeChart.loop_leaves
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.HodgeChart.loop_leaves
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.HodgeChart.liftable_of_velocities
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.HodgeChart.liftable_of_velocities
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.HodgeChart.free_velocity
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.HodgeChart.free_velocity
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.HodgeChart.omissions_iff_velocities
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.HodgeChart.omissions_iff_velocities
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.HodgeChart.velocities_iff_operator
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.HodgeChart.velocities_iff_operator
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.HodgeChart.omissions_iff_operator
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.HodgeChart.omissions_iff_operator
#check ZilberPink.Fuchsian.Infinitesimal.Equations.exists_adapted
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.exists_adapted
#check ZilberPink.Fuchsian.Infinitesimal.Equations.polynomial_iff_operator
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.polynomial_iff_operator
#check ZilberPink.Fuchsian.Infinitesimal.Equations.polynomial_comparison
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.polynomial_comparison
#check ZilberPink.Fuchsian.Infinitesimal.Equations.normalized_degrees_unique
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.normalized_degrees_unique
#check ZilberPink.Fuchsian.Infinitesimal.Equations.normalized_degrees_bound
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.normalized_degrees_bound
#check ZilberPink.Fuchsian.Infinitesimal.Equations.exists_adapted_bounded
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.exists_adapted_bounded
#print ZilberPink.Coordinates.TubeModel.LocalMarks
#print ZilberPink.Coordinates.TubeModel.SeparatedMarks
#print ZilberPink.Coordinates.TubeModel.PolynomialMarks
#print ZilberPink.Coordinates.TubeModel.AlgebraicMarkingGerms
#print ZilberPink.Coordinates.TubeModel.ExceptionalTraceTest
#print ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.IsolatedData
#print ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.IsolatedPolarized
#print ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.isolatedConfigurations
#print ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.AlgebraicIsolatedPoles
#print ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Adjustable
#print ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.BasedPresentation
#print ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.MotionAligns
#print ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.CountableTraces
#print ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.movingValues
#print ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.FillsDisk
#print ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.DetectsTraces
#print ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.OmitsDisks
#print ZilberPink.ScottMotion.AlgebraicMotion
#print ZilberPink.ScottMotion.CountableMotion
#check ZilberPink.Coordinates.LowerDimension.small_critical
#print axioms ZilberPink.Coordinates.LowerDimension.small_critical
#check ZilberPink.Coordinates.LowerDimension.Small.thickSections
#print axioms ZilberPink.Coordinates.LowerDimension.Small.thickSections
#check ZilberPink.Coordinates.LowerDimension.small_off_orbit
#print axioms ZilberPink.Coordinates.LowerDimension.small_off_orbit
#check ZilberPink.Coordinates.LowerDimension.closed_on_specializations
#print axioms ZilberPink.Coordinates.LowerDimension.closed_on_specializations
#check ZilberPink.Coordinates.LowerDimension.algebraic_of_local_fixed
#print axioms ZilberPink.Coordinates.LowerDimension.algebraic_of_local_fixed
#check ZilberPink.Coordinates.LowerDimension.lift_projection
#print axioms ZilberPink.Coordinates.LowerDimension.lift_projection
#check ZilberPink.Coordinates.LowerDimension.orbit_fills_disk
#print axioms ZilberPink.Coordinates.LowerDimension.orbit_fills_disk
#check ZilberPink.Fuchsian.ConjugateReturn.moving_mem_monodromy
#print axioms ZilberPink.Fuchsian.ConjugateReturn.moving_mem_monodromy
#check ZilberPink.Coordinates.TubeModel.small_exceptionalCoefficients
#print axioms ZilberPink.Coordinates.TubeModel.small_exceptionalCoefficients
#check ZilberPink.Coordinates.TubeModel.exceptionalCoefficients_countable
#print axioms ZilberPink.Coordinates.TubeModel.exceptionalCoefficients_countable
#check ZilberPink.Coordinates.TubeModel.exceptionalCoefficients_pathConnected
#print axioms ZilberPink.Coordinates.TubeModel.exceptionalCoefficients_pathConnected
#check ZilberPink.Coordinates.TubeModel.realization_rank_one
#print axioms ZilberPink.Coordinates.TubeModel.realization_rank_one
#check ZilberPink.Coordinates.TubeModel.realization_of_motion
#print axioms ZilberPink.Coordinates.TubeModel.realization_of_motion
#check ZilberPink.Coordinates.TubeModel.marked_polynomial
#print axioms ZilberPink.Coordinates.TubeModel.marked_polynomial
#check ZilberPink.Coordinates.TubeModel.polynomialMarks_iff
#print axioms ZilberPink.Coordinates.TubeModel.polynomialMarks_iff
#check ZilberPink.Coordinates.TubeModel.one_match_of_marking_germs
#print axioms ZilberPink.Coordinates.TubeModel.one_match_of_marking_germs
#check ZilberPink.Coordinates.TubeModel.analyticZilberPink_iff_rational_of_germs
#print axioms ZilberPink.Coordinates.TubeModel.analyticZilberPink_iff_rational_of_germs
#check ZilberPink.Coordinates.TubeModel.one_match_of_separated
#print axioms ZilberPink.Coordinates.TubeModel.one_match_of_separated
#check ZilberPink.Coordinates.TubeModel.analyticZilberPink_iff_rational_of_separated
#print axioms ZilberPink.Coordinates.TubeModel.analyticZilberPink_iff_rational_of_separated
#check ZilberPink.Coordinates.TubeModel.exceptionalMatch_of_omissions
#print axioms ZilberPink.Coordinates.TubeModel.exceptionalMatch_of_omissions
#check ZilberPink.Coordinates.TubeModel.analyticZilberPink_iff_rational_of_omissions
#print axioms ZilberPink.Coordinates.TubeModel.analyticZilberPink_iff_rational_of_omissions
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.countable_isolatedData
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.countable_isolatedData
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.countable_isolatedConfigurations
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.countable_isolatedConfigurations
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.HodgeChart.approach_isolated_polarized
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.HodgeChart.approach_isolated_polarized
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Exceptional.marked_isolated
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Exceptional.marked_isolated
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Exceptional.marked_separated
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Exceptional.marked_separated
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.IsolatedData.algebraic_of_conjugates
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.IsolatedData.algebraic_of_conjugates
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.IsolatedData.algebraic_of_finite
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.IsolatedData.algebraic_of_finite
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.isolated_nonconstant
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.isolated_nonconstant
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Exceptional.persistent_finite
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Exceptional.persistent_finite
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.MotionAligns.persistent
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.MotionAligns.persistent
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.HodgeChart.persistent_adjusted
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.HodgeChart.persistent_adjusted
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.return_disk
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.return_disk
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.OmitsDisks.aligns
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.OmitsDisks.aligns
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.CountableTraces.omitsDisks
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.CountableTraces.omitsDisks
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.countableTraces_scalar
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.countableTraces_scalar
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.countableTraces_group
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.countableTraces_group
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.realization_of_lieCodim
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.realization_of_lieCodim
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.realization_of_residues
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.realization_of_residues
#check ZilberPink.ScottMotion.paired
#print axioms ZilberPink.ScottMotion.paired
#check ZilberPink.ScottMotion.group_criterion
#print axioms ZilberPink.ScottMotion.group_criterion
#check ZilberPink.ScottMotion.scalar_criterion
#print axioms ZilberPink.ScottMotion.scalar_criterion
#check ZilberPink.ScottMotion.ChartData.align_of_finite
#print axioms ZilberPink.ScottMotion.ChartData.align_of_finite
#check ZilberPink.ScottMotion.align
#print axioms ZilberPink.ScottMotion.align
#check ZilberPink.MeridianOrbit.realizes_action
#print axioms ZilberPink.MeridianOrbit.realizes_action
#check ZilberPink.MeridianOrbit.same_place
#print axioms ZilberPink.MeridianOrbit.same_place
#check ZilberPink.MeridianOrbit.reorders_family
#print axioms ZilberPink.MeridianOrbit.reorders_family
#check ZilberPink.MeridianOrbit.reorders_completed
#print axioms ZilberPink.MeridianOrbit.reorders_completed
#check ZilberPink.MeridianOrbit.arithmetic_readings
#print axioms ZilberPink.MeridianOrbit.arithmetic_readings
#check ZilberPink.MeridianOrbit.finite_of_rigidity
#print axioms ZilberPink.MeridianOrbit.finite_of_rigidity
#check ZilberPink.MeridianOrbit.finite_hodge_orbit
#print axioms ZilberPink.MeridianOrbit.finite_hodge_orbit
#check ZilberPink.MeridianOrbit.vertical_lift
#print axioms ZilberPink.MeridianOrbit.vertical_lift
#check ZilberPink.MeridianOrbit.scalar_lifts
#print axioms ZilberPink.MeridianOrbit.scalar_lifts
#check ZilberPink.MeridianOrbit.exists_primitive
#print axioms ZilberPink.MeridianOrbit.exists_primitive
#check ZilberPink.MeridianOrbit.stable_of_finite
#print axioms ZilberPink.MeridianOrbit.stable_of_finite
#check ZilberPink.MeridianOrbit.exists_family
#print axioms ZilberPink.MeridianOrbit.exists_family
#check ZilberPink.MeridianOrbit.stable_betti
#print axioms ZilberPink.MeridianOrbit.stable_betti
#check ZilberPink.MeridianOrbit.primitive_of_meridians
#print axioms ZilberPink.MeridianOrbit.primitive_of_meridians
#check ZilberPink.MeridianOrbit.codim_of_residues
#print axioms ZilberPink.MeridianOrbit.codim_of_residues
#check ZilberPink.ScalarOrbit.normalized_test
#print axioms ZilberPink.ScalarOrbit.normalized_test
#check ZilberPink.ScalarOrbit.index_bound
#print axioms ZilberPink.ScalarOrbit.index_bound
#check ZilberPink.ScalarOrbit.fills_ball
#print axioms ZilberPink.ScalarOrbit.fills_ball
#check ZilberPink.ScalarOrbit.finite_iff_lifts
#print axioms ZilberPink.ScalarOrbit.finite_iff_lifts
#check ZilberPink.ScalarOrbit.orbit_bound
#print axioms ZilberPink.ScalarOrbit.orbit_bound
#check ZilberPink.ScalarOrbit.infinite_readings
#print axioms ZilberPink.ScalarOrbit.infinite_readings
#check ZilberPink.ScalarOrbit.family_criteria
#print axioms ZilberPink.ScalarOrbit.family_criteria
#check ZilberPink.ScalarOrbit.vertical_iff_lifts
#print axioms ZilberPink.ScalarOrbit.vertical_iff_lifts
#check ZilberPink.ScalarOrbit.family_index_bound
#print axioms ZilberPink.ScalarOrbit.family_index_bound
#check ZilberPink.ScalarOrbit.spread_criteria
#print axioms ZilberPink.ScalarOrbit.spread_criteria
#check ZilberPink.ScalarOrbit.plane_adjoint
#print axioms ZilberPink.ScalarOrbit.plane_adjoint
#check ZilberPink.ScalarOrbit.curve_adjoint
#print axioms ZilberPink.ScalarOrbit.curve_adjoint
#check ZilberPink.Fuchsian.MixedWords.recover_pairs
#print axioms ZilberPink.Fuchsian.MixedWords.recover_pairs
#check ZilberPink.Fuchsian.MixedWords.PairAction.algebraic
#print axioms ZilberPink.Fuchsian.MixedWords.PairAction.algebraic
#check ZilberPink.Fuchsian.MixedWords.bracket_frames
#print axioms ZilberPink.Fuchsian.MixedWords.bracket_frames
#check ZilberPink.Fuchsian.MixedWords.arithmetic_iff
#print axioms ZilberPink.Fuchsian.MixedWords.arithmetic_iff
#check ZilberPink.Fuchsian.MixedWords.adjoint_iff
#print axioms ZilberPink.Fuchsian.MixedWords.adjoint_iff
#check ZilberPink.Fuchsian.MixedWords.adjoint_iff_near
#print axioms ZilberPink.Fuchsian.MixedWords.adjoint_iff_near
#check ZilberPink.Fuchsian.ThreePointMovingTest.ordinary_iff
#print axioms ZilberPink.Fuchsian.ThreePointMovingTest.ordinary_iff
#check ZilberPink.Fuchsian.ThreePointMovingTest.dyadic_iff
#print axioms ZilberPink.Fuchsian.ThreePointMovingTest.dyadic_iff
#check ZilberPink.Coordinates.ProjectiveModel.RegularInCharts.dimension_gain_eq_of_fiber
#print axioms ZilberPink.Coordinates.ProjectiveModel.RegularInCharts.dimension_gain_eq_of_fiber
#check ZilberPink.Coordinates.ModelObj.generic_dimension_gain
#print axioms ZilberPink.Coordinates.ModelObj.generic_dimension_gain
#check ZilberPink.Coordinates.Variation.ArithmeticSpecials.generic_defect_gain
#print axioms ZilberPink.Coordinates.Variation.ArithmeticSpecials.generic_defect_gain
#check ZilberPink.Coordinates.Variation.ArithmeticSpecials.finiteOptima_iff_arithmetic_drops
#print axioms ZilberPink.Coordinates.Variation.ArithmeticSpecials.finiteOptima_iff_arithmetic_drops
#check ZilberPink.Coordinates.Variation.ArithmeticSpecials.finiteOptima_iff_arithmetic
#print axioms ZilberPink.Coordinates.Variation.ArithmeticSpecials.finiteOptima_iff_arithmetic
#check ZilberPink.Legendre.Factors.Parameters.finite_optima_of_boundsDrops
#print axioms ZilberPink.Legendre.Factors.Parameters.finite_optima_of_boundsDrops
#check ZilberPink.Legendre.Factors.standard_power_finite_of_special_envelope
#print axioms ZilberPink.Legendre.Factors.standard_power_finite_of_special_envelope
#check ZilberPink.Legendre.Factors.standard_power_finite_nonarithmetic
#print axioms ZilberPink.Legendre.Factors.standard_power_finite_nonarithmetic
#check ZilberPink.Legendre.Factors.Parameters.projection_defect
#print axioms ZilberPink.Legendre.Factors.Parameters.projection_defect
#check ZilberPink.Legendre.Factors.standard_power_finite_of_projected_envelope
#print axioms ZilberPink.Legendre.Factors.standard_power_finite_of_projected_envelope
#check ZilberPink.Coordinates.Variation.RationalTransportIso.loopSquare_eq
#print axioms ZilberPink.Coordinates.Variation.RationalTransportIso.loopSquare_eq
#check ZilberPink.Coordinates.ModelObj.finite_based_piMatrices
#print axioms ZilberPink.Coordinates.ModelObj.finite_based_piMatrices
#check ZilberPink.Coordinates.Variation.intrinsicHeight_point_eq_of_loops
#print axioms ZilberPink.Coordinates.Variation.intrinsicHeight_point_eq_of_loops
#check ZilberPink.Coordinates.ModelObj.finite_pointHeights
#print axioms ZilberPink.Coordinates.ModelObj.finite_pointHeights
#check ZilberPink.Coordinates.AffineLine.finite_movingHeights
#print axioms ZilberPink.Coordinates.AffineLine.finite_movingHeights
#check ZilberPink.Coordinates.AffineLine.uniformMovingHeight_iff
#print axioms ZilberPink.Coordinates.AffineLine.uniformMovingHeight_iff
#check ZilberPink.Coordinates.rationalPointTest_of_movingBits
#print axioms ZilberPink.Coordinates.rationalPointTest_of_movingBits
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.IntegralAt.approx_of_gauge
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.IntegralAt.approx_of_gauge
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.IsolatedData.connection_iff
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.IsolatedData.connection_iff
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.HodgeChart.isolated_with_returns
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.HodgeChart.isolated_with_returns
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.RigidData.entries_iff
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.RigidData.entries_iff
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.RigidData.numerators_iff
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.RigidData.numerators_iff
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.RigidData.countable_threePointNumerators
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.RigidData.countable_threePointNumerators
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.RigidData.threePointConnections_iff_numerators
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.RigidData.threePointConnections_iff_numerators
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.RigidData.countable_allEntries
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.RigidData.countable_allEntries
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.RigidData.exists_integral_radius
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.RigidData.exists_integral_radius
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.RigidData.isolated_insertion
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.RigidData.isolated_insertion
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.RigidData.exists_puncture
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.RigidData.exists_puncture
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.RigidData.threePointConnections_of_four_points
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.RigidData.threePointConnections_of_four_points
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.AlgebraicIsolatedPoles.threePointConnections
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.AlgebraicIsolatedPoles.threePointConnections
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.RigidData.allEntries_iff_poles
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.RigidData.allEntries_iff_poles
#check ZilberPink.Legendre.TriangleCusp.exists_common_cusp
#print axioms ZilberPink.Legendre.TriangleCusp.exists_common_cusp
#check ZilberPink.Legendre.TriangleCusp.finite_pair_correspondences
#print axioms ZilberPink.Legendre.TriangleCusp.finite_pair_correspondences
#check ZilberPink.Legendre.TriangleCusp.finite_frozen_correspondences
#print axioms ZilberPink.Legendre.TriangleCusp.finite_frozen_correspondences
#check ZilberPink.Legendre.TriangleCusp.countable_remainder
#print axioms ZilberPink.Legendre.TriangleCusp.countable_remainder
#check ZilberPink.Legendre.TriangleCusp.surface_positive_drops
#print axioms ZilberPink.Legendre.TriangleCusp.surface_positive_drops
#check ZilberPink.Coordinates.Variation.ArithmeticSpecials.of_gain
#print axioms ZilberPink.Coordinates.Variation.ArithmeticSpecials.of_gain
#check ZilberPink.Legendre.Factors.ordinary_finite_nonarithmetic_le_three
#print axioms ZilberPink.Legendre.Factors.ordinary_finite_nonarithmetic_le_three
#check ZilberPink.Legendre.Factors.cube_finite_nonarithmetic
#print axioms ZilberPink.Legendre.Factors.cube_finite_nonarithmetic
#check ZilberPink.Legendre.Factors.ordinary_finite_iff_arithmeticPoints
#print axioms ZilberPink.Legendre.Factors.ordinary_finite_iff_arithmeticPoints
#check ZilberPink.Legendre.TriangleCusp.zilberPink_of_modular_curve
#print axioms ZilberPink.Legendre.TriangleCusp.zilberPink_of_modular_curve
#check ZilberPink.Legendre.TriangleCusp.three_system_zilberPink
#print axioms ZilberPink.Legendre.TriangleCusp.three_system_zilberPink
#print ZilberPink.Coordinates.TubeModel.generated
#print ZilberPink.Coordinates.TubeModel.RankBound
#print ZilberPink.Coordinates.TubeModel.exceptionalTuples
#print ZilberPink.Coordinates.TubeModel.exceptionalSection
#print ZilberPink.Coordinates.TubeModel.exceptionalCoefficients
#print ZilberPink.Coordinates.TubeModel.UniversalBound
#print ZilberPink.Coordinates.TubeModel.ConjugationInvariance
#check ZilberPink.Coordinates.TubeModel.small_exceptionalTuples
#print axioms ZilberPink.Coordinates.TubeModel.small_exceptionalTuples
#check ZilberPink.Coordinates.TubeModel.exceptionalTuples_meagre
#print axioms ZilberPink.Coordinates.TubeModel.exceptionalTuples_meagre
#check ZilberPink.Coordinates.TubeModel.AlwaysExceptional.of_rank
#print axioms ZilberPink.Coordinates.TubeModel.AlwaysExceptional.of_rank
#check ZilberPink.Coordinates.TubeModel.countable_deficient_rank_one
#print axioms ZilberPink.Coordinates.TubeModel.countable_deficient_rank_one
#check ZilberPink.Coordinates.TubeModel.rank_one_arithmetic_realizations
#print axioms ZilberPink.Coordinates.TubeModel.rank_one_arithmetic_realizations
#check ZilberPink.Coordinates.TubeModel.AlwaysExceptional.mono
#print axioms ZilberPink.Coordinates.TubeModel.AlwaysExceptional.mono
#check ZilberPink.Coordinates.TubeModel.mem_generated_field
#print axioms ZilberPink.Coordinates.TubeModel.mem_generated_field
#check ZilberPink.Coordinates.TubeModel.realization_of_generated
#print axioms ZilberPink.Coordinates.TubeModel.realization_of_generated
#check ZilberPink.Coordinates.TubeModel.exceptionalCoefficients_meagre
#print axioms ZilberPink.Coordinates.TubeModel.exceptionalCoefficients_meagre
#check ZilberPink.Coordinates.TubeModel.exceptionalSection_meagre
#print axioms ZilberPink.Coordinates.TubeModel.exceptionalSection_meagre
#check ZilberPink.Coordinates.TubeModel.match_of_section
#print axioms ZilberPink.Coordinates.TubeModel.match_of_section
#check ZilberPink.Coordinates.TubeModel.meagre_missing_matches
#print axioms ZilberPink.Coordinates.TubeModel.meagre_missing_matches
#check ZilberPink.Coordinates.TubeModel.fixed_target_of_coefficients
#print axioms ZilberPink.Coordinates.TubeModel.fixed_target_of_coefficients
#check ZilberPink.Coordinates.TubeModel.bound_of_generated
#print axioms ZilberPink.Coordinates.TubeModel.bound_of_generated
#check ZilberPink.Coordinates.TubeModel.exists_good_conjugate
#print axioms ZilberPink.Coordinates.TubeModel.exists_good_conjugate
#check ZilberPink.Coordinates.TubeModel.exists_conjugate_bound
#print axioms ZilberPink.Coordinates.TubeModel.exists_conjugate_bound
#check ZilberPink.Coordinates.TubeModel.analyticZilberPink_iff_rational_invariance
#print axioms ZilberPink.Coordinates.TubeModel.analyticZilberPink_iff_rational_invariance
#check ZilberPink.Fuchsian.MeridianLimit.conjugateRep_eq
#print axioms ZilberPink.Fuchsian.MeridianLimit.conjugateRep_eq
#check ZilberPink.Fuchsian.MeridianLimit.Invariant.conjugate
#print axioms ZilberPink.Fuchsian.MeridianLimit.Invariant.conjugate
#check ZilberPink.Fuchsian.FrickeSpin.lift_of_orthogonal
#print axioms ZilberPink.Fuchsian.FrickeSpin.lift_of_orthogonal
#check ZilberPink.Fuchsian.FrickeSpin.algebraic_words
#print axioms ZilberPink.Fuchsian.FrickeSpin.algebraic_words
#check ZilberPink.Fuchsian.ArithmeticConnection.three_point_rank_three
#print axioms ZilberPink.Fuchsian.ArithmeticConnection.three_point_rank_three
#check ZilberPink.Fuchsian.FilteredLine.three_point_le_three
#print axioms ZilberPink.Fuchsian.FilteredLine.three_point_le_three
#check ZilberPink.Fuchsian.exists_threePointConnection_tests_higher
#print axioms ZilberPink.Fuchsian.exists_threePointConnection_tests_higher
#check ZilberPink.Fuchsian.ArithmeticConnection.three_point_small_monodromy
#print axioms ZilberPink.Fuchsian.ArithmeticConnection.three_point_small_monodromy
#check ZilberPink.Fuchsian.exists_threePointConnection_moving_tests
#print axioms ZilberPink.Fuchsian.exists_threePointConnection_moving_tests
#check ZilberPink.Fuchsian.FrickeBlock.algebraic_spectrum
#print axioms ZilberPink.Fuchsian.FrickeBlock.algebraic_spectrum
#check ZilberPink.Fuchsian.ArithmeticConnection.three_point_blocks
#print axioms ZilberPink.Fuchsian.ArithmeticConnection.three_point_blocks
#check ZilberPink.Fuchsian.FrickeIdeal.simple_dimension
#print axioms ZilberPink.Fuchsian.FrickeIdeal.simple_dimension
#check ZilberPink.Fuchsian.InvariantSmallIdeals.description
#print axioms ZilberPink.Fuchsian.InvariantSmallIdeals.description
#check ZilberPink.Fuchsian.ArithmeticConnection.three_point_ideals
#print axioms ZilberPink.Fuchsian.ArithmeticConnection.three_point_ideals
#check ZilberPink.Fuchsian.ArithmeticConnection.three_point_no_permutation
#print axioms ZilberPink.Fuchsian.ArithmeticConnection.three_point_no_permutation
#check ZilberPink.Fuchsian.FrickeIdeal.preserves_of_preconnected
#print axioms ZilberPink.Fuchsian.FrickeIdeal.preserves_of_preconnected
#check ZilberPink.Fuchsian.ArithmeticConnection.three_point_connected_ideals
#print axioms ZilberPink.Fuchsian.ArithmeticConnection.three_point_connected_ideals
#check ZilberPink.Fuchsian.ArithmeticConnection.three_point_prime_small
#print axioms ZilberPink.Fuchsian.ArithmeticConnection.three_point_prime_small
#check ZilberPink.Fuchsian.exists_threePointConnection_residual_tests
#print axioms ZilberPink.Fuchsian.exists_threePointConnection_residual_tests
#check ZilberPink.Fuchsian.ThreePointResidualTest.disconnected
#print axioms ZilberPink.Fuchsian.ThreePointResidualTest.disconnected
#check ZilberPink.Coordinates.Variation.monodromy_dimensions
#print axioms ZilberPink.Coordinates.Variation.monodromy_dimensions
#check ZilberPink.Coordinates.Variation.LocalHodgeRepresentation.reverse_path_height
#print axioms ZilberPink.Coordinates.Variation.LocalHodgeRepresentation.reverse_path_height
#check ZilberPink.Coordinates.Variation.LocalHodgeRepresentation.heightComparison_iff
#print axioms ZilberPink.Coordinates.Variation.LocalHodgeRepresentation.heightComparison_iff
#check ZilberPink.Coordinates.ModelObj.heightPowers_iff_moving
#print axioms ZilberPink.Coordinates.ModelObj.heightPowers_iff_moving
#check ZilberPink.Coordinates.ModelObj.HeightPowers.of_loopMap
#print axioms ZilberPink.Coordinates.ModelObj.HeightPowers.of_loopMap
#check ZilberPink.Coordinates.ModelObj.finite_height_tests
#print axioms ZilberPink.Coordinates.ModelObj.finite_height_tests
#check ZilberPink.Coordinates.Variation.MarkedPointBits.of_loopMap
#print axioms ZilberPink.Coordinates.Variation.MarkedPointBits.of_loopMap
#check ZilberPink.Coordinates.Variation.MarkedPointBits.of_nonmeagre
#print axioms ZilberPink.Coordinates.Variation.MarkedPointBits.of_nonmeagre
#check ZilberPink.Coordinates.Variation.finite_descent_of_exceptional_bits
#print axioms ZilberPink.Coordinates.Variation.finite_descent_of_exceptional_bits
#check ZilberPink.Coordinates.rationalPointTest_of_full_measurements
#print axioms ZilberPink.Coordinates.rationalPointTest_of_full_measurements
#check ZilberPink.Fuchsian.RegularSingular.exists_normalized_frame
#print axioms ZilberPink.Fuchsian.RegularSingular.exists_normalized_frame
#check ZilberPink.Fuchsian.RegularSingular.constant_gauge
#print axioms ZilberPink.Fuchsian.RegularSingular.constant_gauge
#check ZilberPink.Fuchsian.RegularSingular.meridian_similar
#print axioms ZilberPink.Fuchsian.RegularSingular.meridian_similar
#check ZilberPink.Fuchsian.RegularSingular.conjugate_meridian_similar
#print axioms ZilberPink.Fuchsian.RegularSingular.conjugate_meridian_similar
#check ZilberPink.Scott.Circuit.coboundary
#print axioms ZilberPink.Scott.Circuit.coboundary
#check ZilberPink.GroupRigidity.fixed_of_conjugate
#print axioms ZilberPink.GroupRigidity.fixed_of_conjugate
#check ZilberPink.GroupRigidity.fixed_zero
#print axioms ZilberPink.GroupRigidity.fixed_zero
#check ZilberPink.GroupRigidity.algebraic_trace
#print axioms ZilberPink.GroupRigidity.algebraic_trace
#check ZilberPink.GroupRigidity.algebraic_conjugate_trace
#print axioms ZilberPink.GroupRigidity.algebraic_conjugate_trace
#check ZilberPink.GroupRigidity.arithmeticConnection
#print axioms ZilberPink.GroupRigidity.arithmeticConnection
#check ZilberPink.Coordinates.ModelObj.AllFullMatches.of_surjective
#print axioms ZilberPink.Coordinates.ModelObj.AllFullMatches.of_surjective
#check ZilberPink.Coordinates.AffineLine.fullMatches_iff_of_affine
#print axioms ZilberPink.Coordinates.AffineLine.fullMatches_iff_of_affine
#check ZilberPink.Coordinates.AffineLine.fullMatches_of_card_le_two
#print axioms ZilberPink.Coordinates.AffineLine.fullMatches_of_card_le_two
#check ZilberPink.Coordinates.AffineLine.fullMatches_one_parameter
#print axioms ZilberPink.Coordinates.AffineLine.fullMatches_one_parameter
#check ZilberPink.Coordinates.AffineLine.fullMatches_three
#print axioms ZilberPink.Coordinates.AffineLine.fullMatches_three
#check ZilberPink.PathCover.QuadraticSlice.exists_slices
#print axioms ZilberPink.PathCover.QuadraticSlice.exists_slices
#check ZilberPink.PathCover.QuadraticSlice.algebraic_poles
#print axioms ZilberPink.PathCover.QuadraticSlice.algebraic_poles
#check ZilberPink.PathCover.QuadraticSlice.exists_bounded_slices
#print axioms ZilberPink.PathCover.QuadraticSlice.exists_bounded_slices
#check ZilberPink.Coordinates.Variation.FullMonodromyLie.domain_of_loops
#print axioms ZilberPink.Coordinates.Variation.FullMonodromyLie.domain_of_loops
#check ZilberPink.Coordinates.Variation.intrinsicHeight_pullback_point
#print axioms ZilberPink.Coordinates.Variation.intrinsicHeight_pullback_point
#check ZilberPink.Coordinates.AffinePrincipal.exists_witness_origin
#print axioms ZilberPink.Coordinates.AffinePrincipal.exists_witness_origin
#check ZilberPink.Coordinates.rationalPointTest_of_plane_heights
#print axioms ZilberPink.Coordinates.rationalPointTest_of_plane_heights
#check ZilberPink.GroupRigidity.finite_dyadic_of_countable
#print axioms ZilberPink.GroupRigidity.finite_dyadic_of_countable
#check ZilberPink.GroupRigidity.algebraic_trace_of_powers
#print axioms ZilberPink.GroupRigidity.algebraic_trace_of_powers
#check ZilberPink.GroupRigidity.rank_of_meridian
#print axioms ZilberPink.GroupRigidity.rank_of_meridian
#check ZilberPink.GroupRigidity.algebraic_dyadic_trace
#print axioms ZilberPink.GroupRigidity.algebraic_dyadic_trace
#check ZilberPink.GroupRigidity.finite_traceOrbit
#print axioms ZilberPink.GroupRigidity.finite_traceOrbit
#check ZilberPink.GroupRigidity.arithmetic_and_adjoint
#print axioms ZilberPink.GroupRigidity.arithmetic_and_adjoint
#check ZilberPink.GroupRigidity.arithmetic_of_lieCodim
#print axioms ZilberPink.GroupRigidity.arithmetic_of_lieCodim
#check ZilberPink.GroupRigidity.arithmetic_of_residue_ranks
#print axioms ZilberPink.GroupRigidity.arithmetic_of_residue_ranks
#check ZilberPink.GroupRigidity.finite_traceOrbit_blocks
#print axioms ZilberPink.GroupRigidity.finite_traceOrbit_blocks
#check ZilberPink.GroupRigidity.three_point_le_three
#print axioms ZilberPink.GroupRigidity.three_point_le_three
#check ZilberPink.GroupRigidity.three_point_small_monodromy
#print axioms ZilberPink.GroupRigidity.three_point_small_monodromy
#check ZilberPink.GroupRigidity.three_point_ideals
#print axioms ZilberPink.GroupRigidity.three_point_ideals
#print ZilberPink.Coordinates.ExceptionalArithmeticMatch
#print ZilberPink.Coordinates.TubeModel.AlwaysExceptional
#print ZilberPink.Coordinates.TubeModel.Envelope
#print ZilberPink.Coordinates.TubeModel.Presents
#print ZilberPink.Fuchsian.ThreePointConnections
#print ZilberPink.Energy.Characters.Family.VerticalLift.Supported
#print ZilberPink.Energy.Characters.Family.VerticalLift.Persistent
#print ZilberPink.Energy.Characters.Family.VerticalLift.HasFlags
#check ZilberPink.Coordinates.oneArithmeticMatch_iff_exceptional
#print axioms ZilberPink.Coordinates.oneArithmeticMatch_iff_exceptional
#check ZilberPink.Coordinates.analyticZilberPink_iff_rationalPoints_of_exceptionalMatch
#print axioms ZilberPink.Coordinates.analyticZilberPink_iff_rationalPoints_of_exceptionalMatch
#check ZilberPink.Coordinates.LowerDimension.Small.analyticOnNhd_removable
#print axioms ZilberPink.Coordinates.LowerDimension.Small.analyticOnNhd_removable
#check ZilberPink.Coordinates.LowerDimension.Small.cylinder
#print axioms ZilberPink.Coordinates.LowerDimension.Small.cylinder
#check ZilberPink.Coordinates.HorizontalExtension.markedAt_of_small
#print axioms ZilberPink.Coordinates.HorizontalExtension.markedAt_of_small
#check ZilberPink.Coordinates.HorizontalExtension.markedSource_of_small_product
#print axioms ZilberPink.Coordinates.HorizontalExtension.markedSource_of_small_product
#check ZilberPink.Coordinates.TubeModel.exists_envelope_open
#print axioms ZilberPink.Coordinates.TubeModel.exists_envelope_open
#check ZilberPink.Coordinates.TubeModel.exists_ordered_envelope
#print axioms ZilberPink.Coordinates.TubeModel.exists_ordered_envelope
#check ZilberPink.Coordinates.TubeModel.exists_envelope
#print axioms ZilberPink.Coordinates.TubeModel.exists_envelope
#check ZilberPink.Coordinates.TubeModel.envelope_nonempty
#print axioms ZilberPink.Coordinates.TubeModel.envelope_nonempty
#check ZilberPink.Coordinates.TubeModel.Envelope.fullMatches
#print axioms ZilberPink.Coordinates.TubeModel.Envelope.fullMatches
#check ZilberPink.Coordinates.TubeModel.stable
#print axioms ZilberPink.Coordinates.TubeModel.stable
#check ZilberPink.Coordinates.TubeModel.Presents.fiber_regular
#print axioms ZilberPink.Coordinates.TubeModel.Presents.fiber_regular
#check ZilberPink.Coordinates.TubeModel.Presents.section_regular
#print axioms ZilberPink.Coordinates.TubeModel.Presents.section_regular
#check ZilberPink.Coordinates.TubeModel.Presents.hasBasis
#print axioms ZilberPink.Coordinates.TubeModel.Presents.hasBasis
#check ZilberPink.Coordinates.AffinePrincipal.in_punctureSet
#print axioms ZilberPink.Coordinates.AffinePrincipal.in_punctureSet
#check ZilberPink.Coordinates.AffinePrincipal.surjective_unpunctured
#print axioms ZilberPink.Coordinates.AffinePrincipal.surjective_unpunctured
#check ZilberPink.Coordinates.AffinePrincipal.regular_unpunctured
#print axioms ZilberPink.Coordinates.AffinePrincipal.regular_unpunctured
#check ZilberPink.Coordinates.AffinePrincipal.full_match_of_plane
#print axioms ZilberPink.Coordinates.AffinePrincipal.full_match_of_plane
#check ZilberPink.Fuchsian.ArithmeticConnection.iff_polynomial_pull
#print axioms ZilberPink.Fuchsian.ArithmeticConnection.iff_polynomial_pull
#check ZilberPink.Fuchsian.ArithmeticConnection.of_push
#print axioms ZilberPink.Fuchsian.ArithmeticConnection.of_push
#check ZilberPink.Fuchsian.ThreePointConnections.arithmetic
#print axioms ZilberPink.Fuchsian.ThreePointConnections.arithmetic
#check ZilberPink.Fuchsian.threePointConnections_iff
#print axioms ZilberPink.Fuchsian.threePointConnections_iff
#check ZilberPink.Fuchsian.exists_threePointConnection_tests
#print axioms ZilberPink.Fuchsian.exists_threePointConnection_tests
#check ZilberPink.Energy.Characters.Family.arithmetic_family
#print axioms ZilberPink.Energy.Characters.Family.arithmetic_family
#check ZilberPink.Energy.Characters.Family.realization_off_exceptional
#print axioms ZilberPink.Energy.Characters.Family.realization_off_exceptional
#check ZilberPink.Energy.Characters.Family.finiteOptima_off_exceptional
#print axioms ZilberPink.Energy.Characters.Family.finiteOptima_off_exceptional
#check ZilberPink.Energy.Characters.Family.fullMatches_off_exceptional
#print axioms ZilberPink.Energy.Characters.Family.fullMatches_off_exceptional
#check ZilberPink.Energy.Characters.Family.closed_possible
#print axioms ZilberPink.Energy.Characters.Family.closed_possible
#check ZilberPink.Energy.Characters.Family.interior_possible
#print axioms ZilberPink.Energy.Characters.Family.interior_possible
#check ZilberPink.Energy.Characters.Family.interior_off_low
#print axioms ZilberPink.Energy.Characters.Family.interior_off_low
#check ZilberPink.Energy.Characters.Family.propagated
#print axioms ZilberPink.Energy.Characters.Family.propagated
#check ZilberPink.Energy.Characters.Family.tracks_edge
#print axioms ZilberPink.Energy.Characters.Family.tracks_edge
#check ZilberPink.Energy.Characters.Family.range_across
#print axioms ZilberPink.Energy.Characters.Family.range_across
#check ZilberPink.Energy.Characters.Family.before_key
#print axioms ZilberPink.Energy.Characters.Family.before_key
#check ZilberPink.Energy.Characters.Family.factors
#print axioms ZilberPink.Energy.Characters.Family.factors
#check ZilberPink.Energy.Characters.Family.rectangle
#print axioms ZilberPink.Energy.Characters.Family.rectangle
#check ZilberPink.Energy.Characters.Family.near_rectangle
#print axioms ZilberPink.Energy.Characters.Family.near_rectangle
#check ZilberPink.Energy.Characters.Family.VerticalLift.Arrival.full
#print axioms ZilberPink.Energy.Characters.Family.VerticalLift.Arrival.full
#check ZilberPink.Energy.Characters.Family.VerticalLift.Arrival.intertwines
#print axioms ZilberPink.Energy.Characters.Family.VerticalLift.Arrival.intertwines
#check ZilberPink.Energy.Characters.Family.VerticalLift.Arrival.change_exit
#print axioms ZilberPink.Energy.Characters.Family.VerticalLift.Arrival.change_exit
#check ZilberPink.Energy.Characters.Family.VerticalLift.Arrival.independent
#print axioms ZilberPink.Energy.Characters.Family.VerticalLift.Arrival.independent
#check ZilberPink.Energy.Characters.Family.VerticalLift.Arrival.near_endpoint
#print axioms ZilberPink.Energy.Characters.Family.VerticalLift.Arrival.near_endpoint
#check ZilberPink.Energy.Characters.Family.VerticalLift.records_all
#print axioms ZilberPink.Energy.Characters.Family.VerticalLift.records_all
#check ZilberPink.Energy.Characters.Family.VerticalLift.frame_polarized
#print axioms ZilberPink.Energy.Characters.Family.VerticalLift.frame_polarized
#check ZilberPink.Energy.Characters.Family.VerticalLift.frame_piece
#print axioms ZilberPink.Energy.Characters.Family.VerticalLift.frame_piece
#check ZilberPink.Energy.Characters.Family.VerticalLift.frame_deck
#print axioms ZilberPink.Energy.Characters.Family.VerticalLift.frame_deck
#check ZilberPink.Energy.Characters.Family.VerticalLift.continuous_frame
#print axioms ZilberPink.Energy.Characters.Family.VerticalLift.continuous_frame
#check ZilberPink.Energy.Characters.Family.VerticalLift.marked_off_low
#print axioms ZilberPink.Energy.Characters.Family.VerticalLift.marked_off_low
#check ZilberPink.Energy.Characters.Family.VerticalLift.marked_source
#print axioms ZilberPink.Energy.Characters.Family.VerticalLift.marked_source
#check ZilberPink.Energy.Characters.Family.VerticalLift.horizontal_chart
#print axioms ZilberPink.Energy.Characters.Family.VerticalLift.horizontal_chart
#check ZilberPink.Energy.Characters.Family.VerticalLift.hasFlags_of_persistent
#print axioms ZilberPink.Energy.Characters.Family.VerticalLift.hasFlags_of_persistent
#check ZilberPink.Energy.Characters.Family.VerticalLift.Persistent.realization
#print axioms ZilberPink.Energy.Characters.Family.VerticalLift.Persistent.realization
#check ZilberPink.Energy.Characters.Family.VerticalLift.Persistent.lift
#print axioms ZilberPink.Energy.Characters.Family.VerticalLift.Persistent.lift
#check ZilberPink.Energy.Characters.Family.VerticalLift.persistent_off_exceptional
#print axioms ZilberPink.Energy.Characters.Family.VerticalLift.persistent_off_exceptional
#check ZilberPink.Energy.Characters.Family.VerticalLift.persistent_of_approach
#print axioms ZilberPink.Energy.Characters.Family.VerticalLift.persistent_of_approach
#check ZilberPink.Energy.Characters.Family.VerticalLift.persistent_of_locus
#print axioms ZilberPink.Energy.Characters.Family.VerticalLift.persistent_of_locus
#check ZilberPink.Energy.Characters.Family.VerticalLift.persistent_of_curve
#print axioms ZilberPink.Energy.Characters.Family.VerticalLift.persistent_of_curve
#check ZilberPink.Coordinates.ClosedFamily.Gauge.horizontal
#print axioms ZilberPink.Coordinates.ClosedFamily.Gauge.horizontal
#check ZilberPink.Coordinates.ClosedFamily.exists_weakMinimum
#print axioms ZilberPink.Coordinates.ClosedFamily.exists_weakMinimum
#check ZilberPink.Coordinates.ClosedFamily.Gauge.equivariant
#print axioms ZilberPink.Coordinates.ClosedFamily.Gauge.equivariant
#check ZilberPink.Coordinates.ClosedFamily.HasDisk.gauge
#print axioms ZilberPink.Coordinates.ClosedFamily.HasDisk.gauge
#check ZilberPink.Coordinates.ClosedFamily.bound_deck
#print axioms ZilberPink.Coordinates.ClosedFamily.bound_deck
#check ZilberPink.Coordinates.ClosedFamily.Sample.projections
#print axioms ZilberPink.Coordinates.ClosedFamily.Sample.projections
#check ZilberPink.Coordinates.ClosedFamily.real_projection
#print axioms ZilberPink.Coordinates.ClosedFamily.real_projection
#check ZilberPink.Coordinates.ClosedFamily.exists_contracting_direction
#print axioms ZilberPink.Coordinates.ClosedFamily.exists_contracting_direction
#check ZilberPink.Coordinates.ClosedFamily.exists_contracting_gauge
#print axioms ZilberPink.Coordinates.ClosedFamily.exists_contracting_gauge
#check ZilberPink.Coordinates.ClosedFamily.Bound.limit_kernel
#print axioms ZilberPink.Coordinates.ClosedFamily.Bound.limit_kernel
#check ZilberPink.Coordinates.ClosedFamily.real_symmetric_limit
#print axioms ZilberPink.Coordinates.ClosedFamily.real_symmetric_limit
#check ZilberPink.Coordinates.ClosedFamily.isotropic_limit
#print axioms ZilberPink.Coordinates.ClosedFamily.isotropic_limit
#check ZilberPink.Coordinates.ClosedFamily.minimum_limit
#print axioms ZilberPink.Coordinates.ClosedFamily.minimum_limit
#check ZilberPink.Coordinates.ClosedFamily.bounded_of_minimum
#print axioms ZilberPink.Coordinates.ClosedFamily.bounded_of_minimum
#check ZilberPink.Coordinates.ClosedFamily.exists_filtration_limit
#print axioms ZilberPink.Coordinates.ClosedFamily.exists_filtration_limit
#check ZilberPink.Coordinates.ClosedFamily.exists_filtration_of_projections
#print axioms ZilberPink.Coordinates.ClosedFamily.exists_filtration_of_projections
#check ZilberPink.Coordinates.ClosedFamily.realize_windows_general
#print axioms ZilberPink.Coordinates.ClosedFamily.realize_windows_general
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Carries.of_closure_general
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Carries.of_closure_general
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Carries.of_tendsto_general
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Carries.of_tendsto_general
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.isClosed_carries_general
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.isClosed_carries_general
#check ZilberPink.Coordinates.ProjectiveModel.SampleLocus.project
#print axioms ZilberPink.Coordinates.ProjectiveModel.SampleLocus.project
#check ZilberPink.Coordinates.ProjectiveModel.StableOverAlgebraics.subset_of_arithmetic_fiber
#print axioms ZilberPink.Coordinates.ProjectiveModel.StableOverAlgebraics.subset_of_arithmetic_fiber
#check ZilberPink.Coordinates.ModelObj.envelope_image_chartBounded
#print axioms ZilberPink.Coordinates.ModelObj.envelope_image_chartBounded
#check ZilberPink.Coordinates.ModelObj.envelope_image_chartCost
#print axioms ZilberPink.Coordinates.ModelObj.envelope_image_chartCost
#check ZilberPink.Coordinates.Variation.HasHeightComparison.pullback_of_generic
#print axioms ZilberPink.Coordinates.Variation.HasHeightComparison.pullback_of_generic
#check ZilberPink.Coordinates.Variation.HasHeightComparison.pullback_equivariant
#print axioms ZilberPink.Coordinates.Variation.HasHeightComparison.pullback_equivariant
#check ZilberPink.Coordinates.ModelObj.heightPowers_iff_pullbacks
#print axioms ZilberPink.Coordinates.ModelObj.heightPowers_iff_pullbacks
#check ZilberPink.Coordinates.Variation.moving_end_quotient_of_nonmeagre
#print axioms ZilberPink.Coordinates.Variation.moving_end_quotient_of_nonmeagre
#check ZilberPink.Coordinates.ModelObj.ArithmeticPullbacks.moving_heightPowers
#print axioms ZilberPink.Coordinates.ModelObj.ArithmeticPullbacks.moving_heightPowers
#check ZilberPink.Coordinates.ModelObj.ArithmeticPullbacks.finite_of_moving_jets
#print axioms ZilberPink.Coordinates.ModelObj.ArithmeticPullbacks.finite_of_moving_jets
#check ZilberPink.Arithmetic.skew_adjoint_centralizer
#print axioms ZilberPink.Arithmetic.skew_adjoint_centralizer
#check ZilberPink.Coordinates.Variation.genericLie_skew
#print axioms ZilberPink.Coordinates.Variation.genericLie_skew
#check ZilberPink.Coordinates.Variation.fullMonodromyLie_of_adjoint
#print axioms ZilberPink.Coordinates.Variation.fullMonodromyLie_of_adjoint
#check ZilberPink.Coordinates.Variation.MonodromySplit.fullMonodromyLie_of_le
#print axioms ZilberPink.Coordinates.Variation.MonodromySplit.fullMonodromyLie_of_le
#check ZilberPink.Coordinates.Variation.MonodromySplit.fullMonodromyLie_of_matrices
#print axioms ZilberPink.Coordinates.Variation.MonodromySplit.fullMonodromyLie_of_matrices
#check ZilberPink.Coordinates.Variation.MonodromySplit.fullMonodromyLie_of_conjugate_loops
#print axioms ZilberPink.Coordinates.Variation.MonodromySplit.fullMonodromyLie_of_conjugate_loops
#check ZilberPink.Coordinates.ClosedFamily.derived_trace
#print axioms ZilberPink.Coordinates.ClosedFamily.derived_trace
#check ZilberPink.Coordinates.ClosedFamily.grading_difference_selfadjoint
#print axioms ZilberPink.Coordinates.ClosedFamily.grading_difference_selfadjoint
#check ZilberPink.Coordinates.ClosedFamily.eq_zero_of_selfadjoint_trace
#print axioms ZilberPink.Coordinates.ClosedFamily.eq_zero_of_selfadjoint_trace
#check ZilberPink.Coordinates.ClosedFamily.equal_marked_splitting
#print axioms ZilberPink.Coordinates.ClosedFamily.equal_marked_splitting
#check ZilberPink.Coordinates.ClosedFamily.section_parts
#print axioms ZilberPink.Coordinates.ClosedFamily.section_parts
#check ZilberPink.Coordinates.ClosedFamily.same_weilFrame
#print axioms ZilberPink.Coordinates.ClosedFamily.same_weilFrame
#check ZilberPink.Coordinates.ClosedFamily.deck_parts_unique
#print axioms ZilberPink.Coordinates.ClosedFamily.deck_parts_unique
#check ZilberPink.Coordinates.ClosedFamily.tendsto_deck
#print axioms ZilberPink.Coordinates.ClosedFamily.tendsto_deck
#check ZilberPink.Coordinates.ClosedFamily.deck_adjValue_unique
#print axioms ZilberPink.Coordinates.ClosedFamily.deck_adjValue_unique
#check ZilberPink.Coordinates.ClosedFamily.adjoint_tendsto
#print axioms ZilberPink.Coordinates.ClosedFamily.adjoint_tendsto
#check ZilberPink.Coordinates.ClosedFamily.stable_adjoint
#print axioms ZilberPink.Coordinates.ClosedFamily.stable_adjoint
#check ZilberPink.Coordinates.ClosedFamily.along_eq
#print axioms ZilberPink.Coordinates.ClosedFamily.along_eq
#check ZilberPink.Coordinates.ClosedFamily.moving_along
#print axioms ZilberPink.Coordinates.ClosedFamily.moving_along
#check ZilberPink.Coordinates.ClosedFamily.part_interpolation
#print axioms ZilberPink.Coordinates.ClosedFamily.part_interpolation
#check ZilberPink.Coordinates.ClosedFamily.movingParts_along
#print axioms ZilberPink.Coordinates.ClosedFamily.movingParts_along
#check ZilberPink.Coordinates.ClosedFamily.stable_movingParts
#print axioms ZilberPink.Coordinates.ClosedFamily.stable_movingParts
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.nearReading_of_stable
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.nearReading_of_stable
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.near_parts
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.near_parts
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.near_torus
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.near_torus
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.near_adjoint
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.near_adjoint
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.near_lie_adjoint
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.near_lie_adjoint
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.NearReading.tendsto_trans
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.NearReading.tendsto_trans
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.near_moving_torus
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.near_moving_torus
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.near_moving_parts
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.near_moving_parts
#check ZilberPink.Coordinates.Variation.LocalHodgeRepresentation.transported
#print axioms ZilberPink.Coordinates.Variation.LocalHodgeRepresentation.transported
#check ZilberPink.Coordinates.Variation.exists_path_of_intrinsic_height
#print axioms ZilberPink.Coordinates.Variation.exists_path_of_intrinsic_height
#check ZilberPink.Coordinates.Variation.LocalHodgeRepresentation.path_height
#print axioms ZilberPink.Coordinates.Variation.LocalHodgeRepresentation.path_height
#check ZilberPink.Coordinates.Variation.LocalHodgeRepresentation.intrinsic_bound
#print axioms ZilberPink.Coordinates.Variation.LocalHodgeRepresentation.intrinsic_bound
#check ZilberPink.Coordinates.Variation.LocalHodgeRepresentation.heightComparison
#print axioms ZilberPink.Coordinates.Variation.LocalHodgeRepresentation.heightComparison
#check ZilberPink.Coordinates.ModelObj.HeightPowers.representation
#print axioms ZilberPink.Coordinates.ModelObj.HeightPowers.representation
#check ZilberPink.Energy.Characters.Family.VerticalLift.hasFlags_of_tube
#print axioms ZilberPink.Energy.Characters.Family.VerticalLift.hasFlags_of_tube
#check ZilberPink.Energy.Characters.Family.VerticalLift.hasFlags_of_steps
#print axioms ZilberPink.Energy.Characters.Family.VerticalLift.hasFlags_of_steps
#check ZilberPink.Energy.Characters.Family.VerticalLift.exists_inclusion
#print axioms ZilberPink.Energy.Characters.Family.VerticalLift.exists_inclusion
#check ZilberPink.Energy.Characters.Family.VerticalLift.exists_realization
#print axioms ZilberPink.Energy.Characters.Family.VerticalLift.exists_realization
#check ZilberPink.Energy.Characters.Family.VerticalLift.arithmeticFullMatches
#print axioms ZilberPink.Energy.Characters.Family.VerticalLift.arithmeticFullMatches
#check ZilberPink.Energy.Characters.Family.VerticalLift.finiteOptima
#print axioms ZilberPink.Energy.Characters.Family.VerticalLift.finiteOptima
#check ZilberPink.Fuchsian.TotalFamily.exists_path_endpoint
#print axioms ZilberPink.Fuchsian.TotalFamily.exists_path_endpoint
#check ZilberPink.Fuchsian.TotalFamily.exists_path_branch
#print axioms ZilberPink.Fuchsian.TotalFamily.exists_path_branch
#check ZilberPink.Fuchsian.TotalFamily.Atlas.loop_near
#print axioms ZilberPink.Fuchsian.TotalFamily.Atlas.loop_near
#check ZilberPink.Fuchsian.TotalFamily.Atlas.exists_path_disk
#print axioms ZilberPink.Fuchsian.TotalFamily.Atlas.exists_path_disk
#check ZilberPink.Fuchsian.TotalFamily.Atlas.horizontal_branch
#print axioms ZilberPink.Fuchsian.TotalFamily.Atlas.horizontal_branch
#check ZilberPink.Fuchsian.TotalFamily.horizontalFrame_of_velocity
#print axioms ZilberPink.Fuchsian.TotalFamily.horizontalFrame_of_velocity
#check ZilberPink.Fuchsian.TotalFamily.flat_steps_of_move
#print axioms ZilberPink.Fuchsian.TotalFamily.flat_steps_of_move
#check ZilberPink.Fuchsian.TotalFamily.same_along_of_generators
#print axioms ZilberPink.Fuchsian.TotalFamily.same_along_of_generators
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.same_restricted_near
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.same_restricted_near
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.ExtendsLocally.horizontal_near
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.ExtendsLocally.horizontal_near
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Exceptional.horizontal_off_low
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Exceptional.horizontal_off_low
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Transported.algebraicMonodromy_eq
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Transported.algebraicMonodromy_eq
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.near_full
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.near_full
#check ZilberPink.Coordinates.Variation.fullMonodromyLie_iff_torus_at
#print axioms ZilberPink.Coordinates.Variation.fullMonodromyLie_iff_torus_at
#check ZilberPink.Coordinates.RationalGroup.torus_le_near_normalizer
#print axioms ZilberPink.Coordinates.RationalGroup.torus_le_near_normalizer
#check ZilberPink.Coordinates.RegularHom.of_mem_blockGraph
#print axioms ZilberPink.Coordinates.RegularHom.of_mem_blockGraph
#check ZilberPink.Coordinates.Variation.LocalHodgeRepresentation.of_transported
#print axioms ZilberPink.Coordinates.Variation.LocalHodgeRepresentation.of_transported
#check ZilberPink.Coordinates.Variation.localHodgeRepresentation_iff_nonmeagre
#print axioms ZilberPink.Coordinates.Variation.localHodgeRepresentation_iff_nonmeagre
#check ZilberPink.Coordinates.Variation.localHodgeRepresentation_iff_joint_max
#print axioms ZilberPink.Coordinates.Variation.localHodgeRepresentation_iff_joint_max
#check ZilberPink.Coordinates.ModelObj.HeightPowers.of_nonmeagre
#print axioms ZilberPink.Coordinates.ModelObj.HeightPowers.of_nonmeagre
#check ZilberPink.Coordinates.Variation.heightPowers_of_moving_representations
#print axioms ZilberPink.Coordinates.Variation.heightPowers_of_moving_representations
#check ZilberPink.Coordinates.ModelObj.ArithmeticPullbacks.heightPowers_of_nonmeagre
#print axioms ZilberPink.Coordinates.ModelObj.ArithmeticPullbacks.heightPowers_of_nonmeagre
#check ZilberPink.Energy.Characters.Family.inclusion_off_exceptional
#print axioms ZilberPink.Energy.Characters.Family.inclusion_off_exceptional
#check ZilberPink.Energy.Characters.Family.VerticalLift.small_of_no_realization
#print axioms ZilberPink.Energy.Characters.Family.VerticalLift.small_of_no_realization
#check ZilberPink.Energy.Characters.Family.VerticalLift.small_of_missing_match
#print axioms ZilberPink.Energy.Characters.Family.VerticalLift.small_of_missing_match
#print ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.ExtendsLocally
#print ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Exceptional.lowTuples
#print ZilberPink.Energy.Characters.Family.FiniteHodgeOrbit
#print ZilberPink.Energy.Characters.Family.VerticalLift
#print ZilberPink.Energy.Characters.Family.regularPoles
#print ZilberPink.Energy.Characters.Family.supported
#print ZilberPink.Energy.Characters.Family.exceptionalParameters
#print ZilberPink.Coordinates.Configuration.Patch
#print ZilberPink.Coordinates.Configuration.LocallyMarked
#print ZilberPink.Coordinates.LowerDimension.Small
#check ZilberPink.Fuchsian.TensorAction.preserves
#print axioms ZilberPink.Fuchsian.TensorAction.preserves
#check ZilberPink.Fuchsian.ConjugateReturn.return_mem_monodromy
#print axioms ZilberPink.Fuchsian.ConjugateReturn.return_mem_monodromy
#check ZilberPink.Fuchsian.ConjugateReturn.loop_acts
#print axioms ZilberPink.Fuchsian.ConjugateReturn.loop_acts
#check ZilberPink.Fuchsian.ConjugateReturn.comparison_bracket
#print axioms ZilberPink.Fuchsian.ConjugateReturn.comparison_bracket
#check ZilberPink.Fuchsian.FilteredLine.arithmetic_iff_original
#print axioms ZilberPink.Fuchsian.FilteredLine.arithmetic_iff_original
#check ZilberPink.Fuchsian.ArithmeticConnection.iff_moving
#print axioms ZilberPink.Fuchsian.ArithmeticConnection.iff_moving
#check ZilberPink.Fuchsian.ArithmeticConnection.of_finite_monodromy
#print axioms ZilberPink.Fuchsian.ArithmeticConnection.of_finite_monodromy
#check ZilberPink.Fuchsian.ArithmeticConnection.of_rank_le_two
#print axioms ZilberPink.Fuchsian.ArithmeticConnection.of_rank_le_two
#check ZilberPink.Fuchsian.ArithmeticConnection.tensorAction
#print axioms ZilberPink.Fuchsian.ArithmeticConnection.tensorAction
#check ZilberPink.Fuchsian.ArithmeticConnection.sum
#print axioms ZilberPink.Fuchsian.ArithmeticConnection.sum
#check ZilberPink.Fuchsian.IntegralSystem.mem_closure
#print axioms ZilberPink.Fuchsian.IntegralSystem.mem_closure
#check ZilberPink.Fuchsian.IntegralSystem.power_fg
#print axioms ZilberPink.Fuchsian.IntegralSystem.power_fg
#check ZilberPink.Fuchsian.ArithmeticConnection.of_joint_power
#print axioms ZilberPink.Fuchsian.ArithmeticConnection.of_joint_power
#check ZilberPink.Fuchsian.ArithmeticConnection.of_joint_restriction
#print axioms ZilberPink.Fuchsian.ArithmeticConnection.of_joint_restriction
#check ZilberPink.Fuchsian.ArithmeticConnection.of_virtual_tensor
#print axioms ZilberPink.Fuchsian.ArithmeticConnection.of_virtual_tensor
#check ZilberPink.Fuchsian.FilteredLine.both_of_joint_restriction
#print axioms ZilberPink.Fuchsian.FilteredLine.both_of_joint_restriction
#check ZilberPink.Fuchsian.FilteredLine.both_of_virtual_index
#print axioms ZilberPink.Fuchsian.FilteredLine.both_of_virtual_index
#check ZilberPink.Fuchsian.FilteredLine.both_of_virtual_rank_two
#print axioms ZilberPink.Fuchsian.FilteredLine.both_of_virtual_rank_two
#check ZilberPink.Energy.Characters.Family.geometric_family
#print axioms ZilberPink.Energy.Characters.Family.geometric_family
#check ZilberPink.Energy.Characters.Family.finite_hodge_frequently
#print axioms ZilberPink.Energy.Characters.Family.finite_hodge_frequently
#check ZilberPink.Energy.Characters.Family.finite_hodge_on_curve
#print axioms ZilberPink.Energy.Characters.Family.finite_hodge_on_curve
#check ZilberPink.Energy.Characters.Family.finite_hodge_on_model
#print axioms ZilberPink.Energy.Characters.Family.finite_hodge_on_model
#check ZilberPink.Energy.Characters.Family.exceptional_meagre
#print axioms ZilberPink.Energy.Characters.Family.exceptional_meagre
#check ZilberPink.Energy.Characters.Family.exceptional_countable
#print axioms ZilberPink.Energy.Characters.Family.exceptional_countable
#check ZilberPink.Energy.Characters.Family.finite_iff_verticalLift
#print axioms ZilberPink.Energy.Characters.Family.finite_iff_verticalLift
#check ZilberPink.Energy.Characters.Family.finite_iff_vertical
#print axioms ZilberPink.Energy.Characters.Family.finite_iff_vertical
#check ZilberPink.Energy.Characters.Family.moving_orbit_iff
#print axioms ZilberPink.Energy.Characters.Family.moving_orbit_iff
#check ZilberPink.Energy.Characters.Family.finite_hodge_off_low
#print axioms ZilberPink.Energy.Characters.Family.finite_hodge_off_low
#check ZilberPink.Energy.Characters.Family.finite_trace_of_interior
#print axioms ZilberPink.Energy.Characters.Family.finite_trace_of_interior
#check ZilberPink.Energy.Characters.Family.closed_supported
#print axioms ZilberPink.Energy.Characters.Family.closed_supported
#check ZilberPink.Energy.Characters.Family.near_supported
#print axioms ZilberPink.Energy.Characters.Family.near_supported
#check ZilberPink.Energy.Characters.Family.possible_iff_carries
#print axioms ZilberPink.Energy.Characters.Family.possible_iff_carries
#check ZilberPink.Energy.Characters.Family.exists_slide
#print axioms ZilberPink.Energy.Characters.Family.exists_slide
#check ZilberPink.Energy.Characters.Family.nearby_witness
#print axioms ZilberPink.Energy.Characters.Family.nearby_witness
#check ZilberPink.Energy.Characters.Family.finite_trace_of_possible
#print axioms ZilberPink.Energy.Characters.Family.finite_trace_of_possible
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.HodgeChart.extends_locally
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.HodgeChart.extends_locally
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Exceptional.total_of_rank
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Exceptional.total_of_rank
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Exceptional.total_off_low
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Exceptional.total_off_low
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Exceptional.moving_total_off_low
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Exceptional.moving_total_off_low
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Exceptional.fills_ball
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Exceptional.fills_ball
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Exceptional.carries_on_ball
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Exceptional.carries_on_ball
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Exceptional.small_lowTuples
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Exceptional.small_lowTuples
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Exceptional.small_lowCenters
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Exceptional.small_lowCenters
#check ZilberPink.Fuchsian.Infinitesimal.Equations.ProjectionPatches.ParameterBall.compares
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.ProjectionPatches.ParameterBall.compares
#check ZilberPink.Coordinates.Configuration.model_patch
#print axioms ZilberPink.Coordinates.Configuration.model_patch
#check ZilberPink.Coordinates.Configuration.model_dense
#print axioms ZilberPink.Coordinates.Configuration.model_dense
#check ZilberPink.Coordinates.Configuration.LocallyMarked.clopen_interior
#print axioms ZilberPink.Coordinates.Configuration.LocallyMarked.clopen_interior
#check ZilberPink.Coordinates.Configuration.Patch.interior_of_nonexceptional
#print axioms ZilberPink.Coordinates.Configuration.Patch.interior_of_nonexceptional
#check ZilberPink.Coordinates.LowerDimension.Small.ray_bound
#print axioms ZilberPink.Coordinates.LowerDimension.Small.ray_bound
#check ZilberPink.Coordinates.LowerDimension.Small.pathConnected
#print axioms ZilberPink.Coordinates.LowerDimension.Small.pathConnected
#check ZilberPink.Coordinates.LowerDimension.Small.fills
#print axioms ZilberPink.Coordinates.LowerDimension.Small.fills
#check ZilberPink.Coordinates.LowerDimension.Small.meagre_preimage
#print axioms ZilberPink.Coordinates.LowerDimension.Small.meagre_preimage
#check ZilberPink.Coordinates.Variation.MonodromySplit.finite_integer_moving_iff
#print axioms ZilberPink.Coordinates.Variation.MonodromySplit.finite_integer_moving_iff
#check ZilberPink.Coordinates.OrdinaryTrace.plane_iff
#print axioms ZilberPink.Coordinates.OrdinaryTrace.plane_iff
#check ZilberPink.Coordinates.OrdinaryTrace.completed_iff
#print axioms ZilberPink.Coordinates.OrdinaryTrace.completed_iff
#check ZilberPink.Coordinates.ClosedFamily.bound_span
#print axioms ZilberPink.Coordinates.ClosedFamily.bound_span
#check ZilberPink.Coordinates.ClosedFamily.compare_center
#print axioms ZilberPink.Coordinates.ClosedFamily.compare_center
#check ZilberPink.Coordinates.ClosedFamily.Bounded.frame
#print axioms ZilberPink.Coordinates.ClosedFamily.Bounded.frame
#check ZilberPink.Coordinates.ClosedFamily.Bounded.same_limit
#print axioms ZilberPink.Coordinates.ClosedFamily.Bounded.same_limit
#check ZilberPink.Coordinates.ClosedFamily.parts_local
#print axioms ZilberPink.Coordinates.ClosedFamily.parts_local
#check ZilberPink.Coordinates.ClosedFamily.analytic_read
#print axioms ZilberPink.Coordinates.ClosedFamily.analytic_read
#check ZilberPink.Coordinates.ClosedFamily.frame_limit
#print axioms ZilberPink.Coordinates.ClosedFamily.frame_limit
#check ZilberPink.Coordinates.ClosedFamily.horizontal_limit
#print axioms ZilberPink.Coordinates.ClosedFamily.horizontal_limit
#check ZilberPink.Coordinates.ClosedFamily.compare_global
#print axioms ZilberPink.Coordinates.ClosedFamily.compare_global
#check ZilberPink.Coordinates.ClosedFamily.bounded_deck
#print axioms ZilberPink.Coordinates.ClosedFamily.bounded_deck
#check ZilberPink.Coordinates.ClosedFamily.exists_filtration
#print axioms ZilberPink.Coordinates.ClosedFamily.exists_filtration
#check ZilberPink.Coordinates.ClosedFamily.Sample.equivariant
#print axioms ZilberPink.Coordinates.ClosedFamily.Sample.equivariant
#check ZilberPink.Coordinates.ClosedFamily.Sample.rep_eq
#print axioms ZilberPink.Coordinates.ClosedFamily.Sample.rep_eq
#check ZilberPink.Coordinates.ClosedFamily.realize_windows
#print axioms ZilberPink.Coordinates.ClosedFamily.realize_windows
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Carries.sample
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Carries.sample
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Carries.of_closure
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Carries.of_closure
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Carries.of_closure_full
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Carries.of_closure_full
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.weil_mem_loop_span
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.weil_mem_loop_span
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.torus_mem_span_of_noHigh
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.torus_mem_span_of_noHigh
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Carries.of_tendsto
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Carries.of_tendsto
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.isClosed_carries
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.isClosed_carries
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.isClosed_carries_of_noHigh
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.isClosed_carries_of_noHigh
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.isClosed_carries_of_full
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.isClosed_carries_of_full
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.isClosed_carries_of_irreducible
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.isClosed_carries_of_irreducible
#check ZilberPink.Coordinates.RegularHom.exists_local_lift_of_dominant
#print axioms ZilberPink.Coordinates.RegularHom.exists_local_lift_of_dominant
#check ZilberPink.Coordinates.RegularHom.map_lieSpace_of_dominant
#print axioms ZilberPink.Coordinates.RegularHom.map_lieSpace_of_dominant
#check ZilberPink.Coordinates.Variation.LoopMap.map_lie
#print axioms ZilberPink.Coordinates.Variation.LoopMap.map_lie
#check ZilberPink.Coordinates.Variation.LoopMap.moving_quotient
#print axioms ZilberPink.Coordinates.Variation.LoopMap.moving_quotient
#check ZilberPink.Coordinates.Variation.LoopMap.end_quotient
#print axioms ZilberPink.Coordinates.Variation.LoopMap.end_quotient
#check ZilberPink.Coordinates.Variation.EqualLoopTraces.moving_orbit
#print axioms ZilberPink.Coordinates.Variation.EqualLoopTraces.moving_orbit
#check ZilberPink.Coordinates.Variation.LoopMap.moving_intrinsic_of_mark
#print axioms ZilberPink.Coordinates.Variation.LoopMap.moving_intrinsic_of_mark
#check ZilberPink.Coordinates.Variation.LocalHodgeQuotient.endomorphisms
#print axioms ZilberPink.Coordinates.Variation.LocalHodgeQuotient.endomorphisms
#check ZilberPink.Coordinates.ModelObj.arithmeticJointFinite_of_loopMap
#print axioms ZilberPink.Coordinates.ModelObj.arithmeticJointFinite_of_loopMap
#check ZilberPink.Coordinates.ModelObj.moving_intrinsicEstimate_of_loopMap
#print axioms ZilberPink.Coordinates.ModelObj.moving_intrinsicEstimate_of_loopMap
#check ZilberPink.Coordinates.ModelObj.finite_split_comparison_tests
#print axioms ZilberPink.Coordinates.ModelObj.finite_split_comparison_tests
#check ZilberPink.Coordinates.Variation.MarkedPointBits.witnesses
#print axioms ZilberPink.Coordinates.Variation.MarkedPointBits.witnesses
#check ZilberPink.Coordinates.ModelObj.finite_descent_of_loopMap
#print axioms ZilberPink.Coordinates.ModelObj.finite_descent_of_loopMap
#check ZilberPink.Coordinates.rationalPointTest_of_loop_measurements
#print axioms ZilberPink.Coordinates.rationalPointTest_of_loop_measurements
#check ZilberPink.Coordinates.RegularHom.derivative_map
#print axioms ZilberPink.Coordinates.RegularHom.derivative_map
#check ZilberPink.Coordinates.Variation.LocalHodgeRepresentation.generic_quotient
#print axioms ZilberPink.Coordinates.Variation.LocalHodgeRepresentation.generic_quotient
#check ZilberPink.Coordinates.Variation.LocalHodgeRepresentation.moving_end_quotient
#print axioms ZilberPink.Coordinates.Variation.LocalHodgeRepresentation.moving_end_quotient
#check ZilberPink.Coordinates.Variation.LocalHodgeQuotient.of_joint_max
#print axioms ZilberPink.Coordinates.Variation.LocalHodgeQuotient.of_joint_max
#check ZilberPink.Coordinates.Variation.adjoint_quotient_of_nonmeagre
#print axioms ZilberPink.Coordinates.Variation.adjoint_quotient_of_nonmeagre
#check ZilberPink.Coordinates.Variation.optima_subset_of_nonmeagre_representations
#print axioms ZilberPink.Coordinates.Variation.optima_subset_of_nonmeagre_representations
#check ZilberPink.Coordinates.Variation.arithmeticJointFinite_of_nonmeagre_representations
#print axioms ZilberPink.Coordinates.Variation.arithmeticJointFinite_of_nonmeagre_representations
#check ZilberPink.Legendre.Factors.finite_optima_of_elliptic_representations
#print axioms ZilberPink.Legendre.Factors.finite_optima_of_elliptic_representations
#check ZilberPink.Legendre.Factors.zilberPink_of_elliptic_representations
#print axioms ZilberPink.Legendre.Factors.zilberPink_of_elliptic_representations
#check ZilberPink.Coordinates.Variation.exists_fixed_source
#print axioms ZilberPink.Coordinates.Variation.exists_fixed_source
#check ZilberPink.Coordinates.Variation.finiteOptima_of_moving_representations
#print axioms ZilberPink.Coordinates.Variation.finiteOptima_of_moving_representations
#check ZilberPink.Coordinates.Variation.generic_height_of_nonmeagre
#print axioms ZilberPink.Coordinates.Variation.generic_height_of_nonmeagre
#check ZilberPink.Coordinates.rationalPointTest_of_nonmeagre_measurements
#print axioms ZilberPink.Coordinates.rationalPointTest_of_nonmeagre_measurements
#check ZilberPink.Precision.arithmetic_ratio_cost
#print axioms ZilberPink.Precision.arithmetic_ratio_cost
#check ZilberPink.Coordinates.ProjectiveModel.RegularInCharts.point_chartBounded
#print axioms ZilberPink.Coordinates.ProjectiveModel.RegularInCharts.point_chartBounded
#check ZilberPink.Coordinates.Variation.MarkedPointBits.at_reference
#print axioms ZilberPink.Coordinates.Variation.MarkedPointBits.at_reference
#check ZilberPink.Coordinates.Variation.MarkedPointBits.pullback
#print axioms ZilberPink.Coordinates.Variation.MarkedPointBits.pullback
#check ZilberPink.Coordinates.Variation.MarkedPointBits.pullback_equivariant
#print axioms ZilberPink.Coordinates.Variation.MarkedPointBits.pullback_equivariant
#check ZilberPink.Coordinates.Variation.finite_descent_of_regular_measurements
#print axioms ZilberPink.Coordinates.Variation.finite_descent_of_regular_measurements
#print ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Transported
#print ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Carries
#print ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.DescendsAt
#print ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.HasArithmeticEquation
#print ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.HodgeChart.rank
#print ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Exceptional.markedLocus
#print ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Exceptional.descentOn
#print ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Exceptional.UncountableGerm
#print ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Exceptional.separatedOrbits
#print ZilberPink.Fuchsian.Infinitesimal.Equations.ProjectionPatches.SliceIsolation
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.HodgeChart.correct
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.HodgeChart.correct
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.HodgeChart.arithmetic_near
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.HodgeChart.arithmetic_near
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.HodgeChart.separated_connection
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.HodgeChart.separated_connection
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.HodgeChart.full_projection
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.HodgeChart.full_projection
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.HodgeChart.separated_full
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.HodgeChart.separated_full
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.HodgeChart.isolated_iff
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.HodgeChart.isolated_iff
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.HodgeChart.separated_curve
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.HodgeChart.separated_curve
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.HodgeChart.integral_recover
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.HodgeChart.integral_recover
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.HodgeChart.carries_equation
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.HodgeChart.carries_equation
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.HodgeChart.exists_patch
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.HodgeChart.exists_patch
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.HodgeChart.project_piece
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.HodgeChart.project_piece
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Exceptional.countable_isolatedTuples
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Exceptional.countable_isolatedTuples
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Exceptional.mobile_on_curve
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Exceptional.mobile_on_curve
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Exceptional.covered_locus
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Exceptional.covered_locus
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Exceptional.marked_center
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Exceptional.marked_center
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Exceptional.slice_of_twists
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Exceptional.slice_of_twists
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Exceptional.analytic_transport
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Exceptional.analytic_transport
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Exceptional.separated_transport
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Exceptional.separated_transport
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Exceptional.marked_open_on_curve
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Exceptional.marked_open_on_curve
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Exceptional.separated_on_curve
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Exceptional.separated_on_curve
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Exceptional.MeetsSpheres.uncountable
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Exceptional.MeetsSpheres.uncountable
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Exceptional.separated_of_spheres
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Exceptional.separated_of_spheres
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Exceptional.separated_of_twists
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Exceptional.separated_of_twists
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Exceptional.lift_separated
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Exceptional.lift_separated
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Exceptional.finiteIndex_of_analytic
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Exceptional.finiteIndex_of_analytic
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Exceptional.finiteIndex_of_curve
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.Exceptional.finiteIndex_of_curve
#check ZilberPink.Fuchsian.Infinitesimal.Equations.ProjectionPatches.Covered.analytic
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.ProjectionPatches.Covered.analytic
#check ZilberPink.ComplexGerms.ApproachingTwists.on_sphere
#print axioms ZilberPink.ComplexGerms.ApproachingTwists.on_sphere
#check ZilberPink.Fuchsian.BoundaryFamily.PolyFrame.adapt
#print axioms ZilberPink.Fuchsian.BoundaryFamily.PolyFrame.adapt
#check ZilberPink.Fuchsian.BoundaryFamily.PolyFrame.shear
#print axioms ZilberPink.Fuchsian.BoundaryFamily.PolyFrame.shear
#check ZilberPink.Fuchsian.BoundaryFamily.ArithmeticEnd.ramified
#print axioms ZilberPink.Fuchsian.BoundaryFamily.ArithmeticEnd.ramified
#check ZilberPink.Fuchsian.BoundaryFamily.ArithmeticEnd.exists_test
#print axioms ZilberPink.Fuchsian.BoundaryFamily.ArithmeticEnd.exists_test
#check ZilberPink.Fuchsian.BoundaryFamily.Center.arithmetic_polar
#print axioms ZilberPink.Fuchsian.BoundaryFamily.Center.arithmetic_polar
#check ZilberPink.Fuchsian.BoundaryFamily.last_residue
#print axioms ZilberPink.Fuchsian.BoundaryFamily.last_residue
#check ZilberPink.Fuchsian.BoundaryFamily.SplitProfile.regular_finite
#print axioms ZilberPink.Fuchsian.BoundaryFamily.SplitProfile.regular_finite
#check ZilberPink.Fuchsian.BoundaryFamily.SplitProfile.regular_last
#print axioms ZilberPink.Fuchsian.BoundaryFamily.SplitProfile.regular_last
#check ZilberPink.Fuchsian.BoundaryFamily.SplitProfile.finite_end
#print axioms ZilberPink.Fuchsian.BoundaryFamily.SplitProfile.finite_end
#check ZilberPink.Fuchsian.BoundaryFamily.SplitProfile.infinite_end
#print axioms ZilberPink.Fuchsian.BoundaryFamily.SplitProfile.infinite_end
#check ZilberPink.Fuchsian.BoundaryFamily.SplitProfile.polar_leaf
#print axioms ZilberPink.Fuchsian.BoundaryFamily.SplitProfile.polar_leaf
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.HodgeChart.polar_leaf
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.HodgeChart.polar_leaf
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.HodgeChart.polar_near
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.HodgeChart.polar_near
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.HodgeChart.supports_near
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.HodgeChart.supports_near
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.HodgeChart.ends_near
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.HodgeChart.ends_near
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.HodgeChart.separated_near
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.HodgeChart.separated_near
#check ZilberPink.Coordinates.HiggsGerm.EndVanishing.horizontal
#print axioms ZilberPink.Coordinates.HiggsGerm.EndVanishing.horizontal
#check ZilberPink.Fuchsian.TotalFamily.derivative_velocity
#print axioms ZilberPink.Fuchsian.TotalFamily.derivative_velocity
#check ZilberPink.Fuchsian.TotalFamily.derivative_transverse
#print axioms ZilberPink.Fuchsian.TotalFamily.derivative_transverse
#check ZilberPink.Fuchsian.TotalFamily.fiber_covariant
#print axioms ZilberPink.Fuchsian.TotalFamily.fiber_covariant
#check ZilberPink.Fuchsian.TotalFamily.moving_displacement
#print axioms ZilberPink.Fuchsian.TotalFamily.moving_displacement
#check ZilberPink.Fuchsian.TotalFamily.end_displacement
#print axioms ZilberPink.Fuchsian.TotalFamily.end_displacement
#check ZilberPink.Fuchsian.TotalFamily.horizontal_of_ends
#print axioms ZilberPink.Fuchsian.TotalFamily.horizontal_of_ends
#check ZilberPink.Fuchsian.TotalFamily.test_iff
#print axioms ZilberPink.Fuchsian.TotalFamily.test_iff
#check ZilberPink.Fuchsian.TotalFamily.Test.near
#print axioms ZilberPink.Fuchsian.TotalFamily.Test.near
#check ZilberPink.Fuchsian.TotalFamily.noHighFixed_of_full
#print axioms ZilberPink.Fuchsian.TotalFamily.noHighFixed_of_full
#check ZilberPink.Fuchsian.TotalFamily.noHighFixed_of_irreducible
#print axioms ZilberPink.Fuchsian.TotalFamily.noHighFixed_of_irreducible
#check ZilberPink.Fuchsian.TotalFamily.recenter_profile
#print axioms ZilberPink.Fuchsian.TotalFamily.recenter_profile
#check ZilberPink.Fuchsian.TotalFamily.horizontal_leaf
#print axioms ZilberPink.Fuchsian.TotalFamily.horizontal_leaf
#check ZilberPink.Fuchsian.TotalFamily.Atlas.initial
#print axioms ZilberPink.Fuchsian.TotalFamily.Atlas.initial
#check ZilberPink.Fuchsian.TotalFamily.Atlas.locallyConstant
#print axioms ZilberPink.Fuchsian.TotalFamily.Atlas.locallyConstant
#check ZilberPink.Fuchsian.TotalFamily.Atlas.cast_change
#print axioms ZilberPink.Fuchsian.TotalFamily.Atlas.cast_change
#check ZilberPink.Fuchsian.TotalFamily.Atlas.cocycle
#print axioms ZilberPink.Fuchsian.TotalFamily.Atlas.cocycle
#check ZilberPink.Fuchsian.TotalFamily.Atlas.lattice_isCoveringMap
#print axioms ZilberPink.Fuchsian.TotalFamily.Atlas.lattice_isCoveringMap
#check ZilberPink.Fuchsian.TotalFamily.Atlas.compatible
#print axioms ZilberPink.Fuchsian.TotalFamily.Atlas.compatible
#check ZilberPink.Fuchsian.TotalFamily.Atlas.transverse
#print axioms ZilberPink.Fuchsian.TotalFamily.Atlas.transverse
#check ZilberPink.Fuchsian.TotalFamily.Atlas.variation
#print axioms ZilberPink.Fuchsian.TotalFamily.Atlas.variation
#check ZilberPink.Fuchsian.TotalFamily.Atlas.center
#print axioms ZilberPink.Fuchsian.TotalFamily.Atlas.center
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.HodgeChart.total_leaf
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.HodgeChart.total_leaf
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.HodgeChart.total_slice
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.HodgeChart.total_slice
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.HodgeChart.total_slice_of_full
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.HodgeChart.total_slice_of_full
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.exists_total_chart_of_full
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.exists_total_chart_of_full
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.exists_total_chart_of_irreducible
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.exists_total_chart_of_irreducible
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.exists_moving_total_chart
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.exists_moving_total_chart
#check ZilberPink.Coordinates.IntegralImages.boundedSpan_map
#print axioms ZilberPink.Coordinates.IntegralImages.boundedSpan_map
#check ZilberPink.Coordinates.IntegralImages.basisHeight_map
#print axioms ZilberPink.Coordinates.IntegralImages.basisHeight_map
#check ZilberPink.Coordinates.Variation.LocalLinearLieImage.height_on_compact
#print axioms ZilberPink.Coordinates.Variation.LocalLinearLieImage.height_on_compact
#check ZilberPink.Coordinates.Variation.LocalLinearLieImage.subpower_height_of_limit
#print axioms ZilberPink.Coordinates.Variation.LocalLinearLieImage.subpower_height_of_limit
#check ZilberPink.Coordinates.Variation.LocalLinearLieImage.arithmetic_bases
#print axioms ZilberPink.Coordinates.Variation.LocalLinearLieImage.arithmetic_bases
#check ZilberPink.Coordinates.Variation.LocalLinearLieImage.compact_comparison
#print axioms ZilberPink.Coordinates.Variation.LocalLinearLieImage.compact_comparison
#check ZilberPink.Coordinates.Variation.LocalHodgeRepresentation.optimalHeightBound
#print axioms ZilberPink.Coordinates.Variation.LocalHodgeRepresentation.optimalHeightBound
#check ZilberPink.Coordinates.Variation.HasHeightComparison.endomorphisms
#print axioms ZilberPink.Coordinates.Variation.HasHeightComparison.endomorphisms
#check ZilberPink.Legendre.IsogenyHeight.detection_of_full
#print axioms ZilberPink.Legendre.IsogenyHeight.detection_of_full
#check ZilberPink.Legendre.IsogenyHeight.determinantBound_iff_cube_comparison
#print axioms ZilberPink.Legendre.IsogenyHeight.determinantBound_iff_cube_comparison
#check ZilberPink.Legendre.IsogenyHeight.ellipticSum_heightComparison_power
#print axioms ZilberPink.Legendre.IsogenyHeight.ellipticSum_heightComparison_power
#check ZilberPink.Legendre.IsogenyHeight.ellipticSum_comparedPowers
#print axioms ZilberPink.Legendre.IsogenyHeight.ellipticSum_comparedPowers
#check ZilberPink.Legendre.IsogenyHeight.ellipticSum_full_representation_bases
#print axioms ZilberPink.Legendre.IsogenyHeight.ellipticSum_full_representation_bases
#check ZilberPink.Coordinates.RationalChange.exists_finite_corrections
#print axioms ZilberPink.Coordinates.RationalChange.exists_finite_corrections
#check ZilberPink.Coordinates.Variation.PolarizedIsogenies.path
#print axioms ZilberPink.Coordinates.Variation.PolarizedIsogenies.path
#check ZilberPink.Coordinates.Variation.PathIsogeny.finite_mark_changes
#print axioms ZilberPink.Coordinates.Variation.PathIsogeny.finite_mark_changes
#check ZilberPink.Coordinates.Variation.PathIsogeny.mark_height
#print axioms ZilberPink.Coordinates.Variation.PathIsogeny.mark_height
#check ZilberPink.Coordinates.Variation.hasHeightComparison_iff_all_bases
#print axioms ZilberPink.Coordinates.Variation.hasHeightComparison_iff_all_bases
#check ZilberPink.Coordinates.Variation.PolarizedIsogenies.comparison_iff
#print axioms ZilberPink.Coordinates.Variation.PolarizedIsogenies.comparison_iff
#check ZilberPink.Coordinates.Variation.ReferenceLattice.comparison_iff
#print axioms ZilberPink.Coordinates.Variation.ReferenceLattice.comparison_iff
#check ZilberPink.Coordinates.ModelObj.power_comparison_iff_of_isogenies
#print axioms ZilberPink.Coordinates.ModelObj.power_comparison_iff_of_isogenies
#check ZilberPink.Coordinates.ModelObj.power_comparison_iff_of_lattice
#print axioms ZilberPink.Coordinates.ModelObj.power_comparison_iff_of_lattice
#check ZilberPink.MetricCompact.quadratic_twist
#print axioms ZilberPink.MetricCompact.quadratic_twist
#check ZilberPink.Coordinates.MTQuotient.Compatible.exists_section
#print axioms ZilberPink.Coordinates.MTQuotient.Compatible.exists_section
#check ZilberPink.Coordinates.MTQuotient.uniform_pair_quotient
#print axioms ZilberPink.Coordinates.MTQuotient.uniform_pair_quotient
#check ZilberPink.Coordinates.Variation.LocalHodgeQuotient.transported
#print axioms ZilberPink.Coordinates.Variation.LocalHodgeQuotient.transported
#check ZilberPink.Coordinates.Variation.LocalHodgeQuotient.intrinsic_of_mark
#print axioms ZilberPink.Coordinates.Variation.LocalHodgeQuotient.intrinsic_of_mark
#check ZilberPink.Coordinates.Variation.LocalHodgeQuotient.arithmetic_height
#print axioms ZilberPink.Coordinates.Variation.LocalHodgeQuotient.arithmetic_height
#check ZilberPink.Coordinates.Variation.LocalHodgeQuotient.optimalHeightBound
#print axioms ZilberPink.Coordinates.Variation.LocalHodgeQuotient.optimalHeightBound
#check ZilberPink.Coordinates.Variation.ReferenceLattice.intrinsic_comparable
#print axioms ZilberPink.Coordinates.Variation.ReferenceLattice.intrinsic_comparable
#check ZilberPink.Coordinates.Variation.ReferenceLattice.optimalHeightBound_iff
#print axioms ZilberPink.Coordinates.Variation.ReferenceLattice.optimalHeightBound_iff
#check ZilberPink.Coordinates.Variation.MonodromySplit.moving_intrinsicEstimate
#print axioms ZilberPink.Coordinates.Variation.MonodromySplit.moving_intrinsicEstimate
#check ZilberPink.Legendre.IsogenyHeight.ellipticSum_quotient_height
#print axioms ZilberPink.Legendre.IsogenyHeight.ellipticSum_quotient_height
#check ZilberPink.Coordinates.Variation.end_directSum_subobject
#print axioms ZilberPink.Coordinates.Variation.end_directSum_subobject
#check ZilberPink.Coordinates.ModelObj.moving_intrinsicEstimate_power
#print axioms ZilberPink.Coordinates.ModelObj.moving_intrinsicEstimate_power
#check ZilberPink.Coordinates.ModelObj.arithmeticJointFinite_of_moving_jets
#print axioms ZilberPink.Coordinates.ModelObj.arithmeticJointFinite_of_moving_jets
#check ZilberPink.Legendre.IsogenyHeight.ellipticSum_jointFinite_of_moving
#print axioms ZilberPink.Legendre.IsogenyHeight.ellipticSum_jointFinite_of_moving
#check ZilberPink.Fuchsian.ConjugateReturn.conjugate_span_le
#print axioms ZilberPink.Fuchsian.ConjugateReturn.conjugate_span_le
#check ZilberPink.Fuchsian.ConjugateReturn.finite_shortLoops
#print axioms ZilberPink.Fuchsian.ConjugateReturn.finite_shortLoops
#check ZilberPink.Fuchsian.ConjugateReturn.iff_one_short
#print axioms ZilberPink.Fuchsian.ConjugateReturn.iff_one_short
#check ZilberPink.Fuchsian.ConjugateReturn.iff_countable_short
#print axioms ZilberPink.Fuchsian.ConjugateReturn.iff_countable_short
#check ZilberPink.Fuchsian.ConjugateReturn.iff_algebraic_short
#print axioms ZilberPink.Fuchsian.ConjugateReturn.iff_algebraic_short
#check ZilberPink.Fuchsian.ConjugateReturn.iff_real_short
#print axioms ZilberPink.Fuchsian.ConjugateReturn.iff_real_short
#check ZilberPink.Fuchsian.ConjugateReturn.iff_bounded_short
#print axioms ZilberPink.Fuchsian.ConjugateReturn.iff_bounded_short
#check ZilberPink.Fuchsian.ConjugateReturn.iff_nondense_short
#print axioms ZilberPink.Fuchsian.ConjugateReturn.iff_nondense_short
#check ZilberPink.Fuchsian.ConjugateReturn.exists_dense_trace
#print axioms ZilberPink.Fuchsian.ConjugateReturn.exists_dense_trace
#check ZilberPink.Fuchsian.ConjugateReturn.moving_iff_one_short
#print axioms ZilberPink.Fuchsian.ConjugateReturn.moving_iff_one_short
#check ZilberPink.Fuchsian.ConjugateReturn.moving_iff_nondense_short
#print axioms ZilberPink.Fuchsian.ConjugateReturn.moving_iff_nondense_short
#check ZilberPink.Fuchsian.ConjugateReturn.moving_of_original_short
#print axioms ZilberPink.Fuchsian.ConjugateReturn.moving_of_original_short
#check ZilberPink.Coordinates.ProjectiveModel.finite_range_of_nondense
#print axioms ZilberPink.Coordinates.ProjectiveModel.finite_range_of_nondense
#check ZilberPink.Coordinates.ProjectiveModel.StableOverAlgebraics.constant_of_countable_values
#print axioms ZilberPink.Coordinates.ProjectiveModel.StableOverAlgebraics.constant_of_countable_values
#check ZilberPink.Arithmetic.matrix_match_of_trace
#print axioms ZilberPink.Arithmetic.matrix_match_of_trace
#check ZilberPink.Fuchsian.ConjugateReturn.iff_one
#print axioms ZilberPink.Fuchsian.ConjugateReturn.iff_one
#check ZilberPink.Fuchsian.ConjugateReturn.iff_algebraic
#print axioms ZilberPink.Fuchsian.ConjugateReturn.iff_algebraic
#check ZilberPink.Fuchsian.ConjugateReturn.of_conjugate_realizations
#print axioms ZilberPink.Fuchsian.ConjugateReturn.of_conjugate_realizations
#check ZilberPink.Fuchsian.ConjugateReturn.moving_iff_algebraic
#print axioms ZilberPink.Fuchsian.ConjugateReturn.moving_iff_algebraic
#check ZilberPink.Fuchsian.ConjugateReturn.moving_iff_one
#print axioms ZilberPink.Fuchsian.ConjugateReturn.moving_iff_one
#check ZilberPink.ArithmeticDerivation.algebraic_of_ramification
#print axioms ZilberPink.ArithmeticDerivation.algebraic_of_ramification
#check ZilberPink.Legendre.ModularDescent.arithmetic_j
#print axioms ZilberPink.Legendre.ModularDescent.arithmetic_j
#check ZilberPink.Fuchsian.ProjectiveWitness.arithmetic
#print axioms ZilberPink.Fuchsian.ProjectiveWitness.arithmetic
#check ZilberPink.Legendre.ModularDescent.arithmetic_upper
#print axioms ZilberPink.Legendre.ModularDescent.arithmetic_upper
#check ZilberPink.Coordinates.Variation.elliptic_shift
#print axioms ZilberPink.Coordinates.Variation.elliptic_shift
#check ZilberPink.Fuchsian.arithmetic_rank_two_positive
#print axioms ZilberPink.Fuchsian.arithmetic_rank_two_positive
#check ZilberPink.Fuchsian.filtered_rank_two_positive
#print axioms ZilberPink.Fuchsian.filtered_rank_two_positive
#check ZilberPink.Fuchsian.moving_rank_two_positive
#print axioms ZilberPink.Fuchsian.moving_rank_two_positive
#print ZilberPink.Fuchsian.Infinitesimal.Equations.parameterClosure
#print ZilberPink.Fuchsian.Infinitesimal.Equations.FilteredData
#print ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.HodgeChart
#print ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.HasPresentationChart
#print ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.BettiLevel
#print ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.StableEnds
#print ZilberPink.Fuchsian.RealizedFamily.PolarizedRealization
#print ZilberPink.Fuchsian.RealizedFamily.EveryPolar
#print ZilberPink.Fuchsian.ArithmeticConnection
#check ZilberPink.Coordinates.FreeCoordinates.frequently_saturated
#print axioms ZilberPink.Coordinates.FreeCoordinates.frequently_saturated
#check ZilberPink.Fuchsian.Infinitesimal.Equations.variation_free_leaves
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.variation_free_leaves
#check ZilberPink.Fuchsian.Infinitesimal.Equations.observed_separation
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.observed_separation
#check ZilberPink.Fuchsian.Infinitesimal.Equations.filtered_presentation
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.filtered_presentation
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.filtered_iff
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.filtered_iff
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.variation_leaves
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.variation_leaves
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.BettiLevel.realized_iff
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.BettiLevel.realized_iff
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.HodgeChart.central_realized
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.HodgeChart.central_realized
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.HodgeChart.compact
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.HodgeChart.compact
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.HodgeChart.ends_iff
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.HodgeChart.ends_iff
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.HodgeChart.level_closure
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.HodgeChart.level_closure
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.HodgeChart.separated
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.HodgeChart.separated
#check ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.exists_hodge_chart
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered.exists_hodge_chart
#check ZilberPink.Fuchsian.Infinitesimal.Equations.ArithmeticLeaves.closure_eq
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.ArithmeticLeaves.closure_eq
#check ZilberPink.Fuchsian.Infinitesimal.Equations.reframe_approx
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.reframe_approx
#check ZilberPink.Fuchsian.RealizedFamily.PositiveSystem.exists_variation
#print axioms ZilberPink.Fuchsian.RealizedFamily.PositiveSystem.exists_variation
#check ZilberPink.Fuchsian.RealizedFamily.Matches.criterion
#print axioms ZilberPink.Fuchsian.RealizedFamily.Matches.criterion
#check ZilberPink.Coordinates.ProjectiveModel.StableOverAlgebraics.algebraic_value_budget
#print axioms ZilberPink.Coordinates.ProjectiveModel.StableOverAlgebraics.algebraic_value_budget
#check ZilberPink.Coordinates.ProjectiveModel.StableOverAlgebraics.exists_small_point
#print axioms ZilberPink.Coordinates.ProjectiveModel.StableOverAlgebraics.exists_small_point
#check ZilberPink.Coordinates.Variation.IsElliptic.point_height
#print axioms ZilberPink.Coordinates.Variation.IsElliptic.point_height
#check ZilberPink.Coordinates.Variation.ArithmeticPointHeightBound.optimal_of_period_le_one
#print axioms ZilberPink.Coordinates.Variation.ArithmeticPointHeightBound.optimal_of_period_le_one
#check ZilberPink.Legendre.Factors.ellipticSum_zero_bases
#print axioms ZilberPink.Legendre.Factors.ellipticSum_zero_bases
#check ZilberPink.Legendre.Factors.ellipticSum_zero_height
#print axioms ZilberPink.Legendre.Factors.ellipticSum_zero_height
#check ZilberPink.Legendre.Factors.ellipticSum_optimalHeightBound
#print axioms ZilberPink.Legendre.Factors.ellipticSum_optimalHeightBound
#check ZilberPink.ArithmeticOrbit.degree_of_closed_graphs
#print axioms ZilberPink.ArithmeticOrbit.degree_of_closed_graphs
#check ZilberPink.Legendre.IsogenyHeight.transcendental_index_of_closed_graphs
#print axioms ZilberPink.Legendre.IsogenyHeight.transcendental_index_of_closed_graphs
#check ZilberPink.Legendre.IsogenyHeight.ellipticSum_cost
#print axioms ZilberPink.Legendre.IsogenyHeight.ellipticSum_cost
#check ZilberPink.Legendre.IsogenyHeight.ellipticSum_height_of_determinants
#print axioms ZilberPink.Legendre.IsogenyHeight.ellipticSum_height_of_determinants
#check ZilberPink.Fuchsian.Physical.kernel_of_positive
#print axioms ZilberPink.Fuchsian.Physical.kernel_of_positive
#check ZilberPink.Fuchsian.Physical.comparison_of_similar
#print axioms ZilberPink.Fuchsian.Physical.comparison_of_similar
#check ZilberPink.Fuchsian.Physical.comparison_conjugate
#print axioms ZilberPink.Fuchsian.Physical.comparison_conjugate
#check ZilberPink.Fuchsian.Physical.codim_log
#print axioms ZilberPink.Fuchsian.Physical.codim_log
#check ZilberPink.Fuchsian.Physical.codim_meridian
#print axioms ZilberPink.Fuchsian.Physical.codim_meridian
#check ZilberPink.Fuchsian.Physical.cost_eq_local
#print axioms ZilberPink.Fuchsian.Physical.cost_eq_local
#check ZilberPink.Fuchsian.Physical.positive_iff_index
#print axioms ZilberPink.Fuchsian.Physical.positive_iff_index
#check ZilberPink.Fuchsian.Physical.arithmetic_of_index
#print axioms ZilberPink.Fuchsian.Physical.arithmetic_of_index
#check ZilberPink.Fuchsian.Physical.arithmetic_rank_two
#print axioms ZilberPink.Fuchsian.Physical.arithmetic_rank_two
#check ZilberPink.Fuchsian.Physical.arithmetic_filtered_of_index
#print axioms ZilberPink.Fuchsian.Physical.arithmetic_filtered_of_index
#check ZilberPink.Fuchsian.Physical.arithmetic_moving_of_index
#print axioms ZilberPink.Fuchsian.Physical.arithmetic_moving_of_index
#check ZilberPink.Coordinates.HiggsGerm.Section.flat
#print axioms ZilberPink.Coordinates.HiggsGerm.Section.flat
#check ZilberPink.Coordinates.HiggsGerm.Section.log_maximum
#print axioms ZilberPink.Coordinates.HiggsGerm.Section.log_maximum
#check ZilberPink.Coordinates.HiggsGerm.Field.transport
#print axioms ZilberPink.Coordinates.HiggsGerm.Field.transport
#check ZilberPink.Coordinates.HiggsGerm.endVanishing_of_full
#print axioms ZilberPink.Coordinates.HiggsGerm.endVanishing_of_full
#check ZilberPink.Coordinates.HiggsGerm.endVanishing_of_irreducible
#print axioms ZilberPink.Coordinates.HiggsGerm.endVanishing_of_irreducible
#check ZilberPink.Coordinates.HiggsGerm.TameAt.estimate
#print axioms ZilberPink.Coordinates.HiggsGerm.TameAt.estimate
#check ZilberPink.Fuchsian.Realization.preserves_of_infinitesimal
#print axioms ZilberPink.Fuchsian.Realization.preserves_of_infinitesimal
#check ZilberPink.ArithmeticDerivation.detects
#print axioms ZilberPink.ArithmeticDerivation.detects
#check ZilberPink.ArithmeticDerivation.invariant_upper
#print axioms ZilberPink.ArithmeticDerivation.invariant_upper
#check ZilberPink.ArithmeticDerivation.approximate_upper
#print axioms ZilberPink.ArithmeticDerivation.approximate_upper
#check ZilberPink.ArithmeticDerivation.FieldComparison.tame
#print axioms ZilberPink.ArithmeticDerivation.FieldComparison.tame
#check ZilberPink.ArithmeticDerivation.ArithmeticComparison.vector
#print axioms ZilberPink.ArithmeticDerivation.ArithmeticComparison.vector
#check ZilberPink.Fuchsian.ArithmeticConnection.filtered
#print axioms ZilberPink.Fuchsian.ArithmeticConnection.filtered
#check ZilberPink.Fuchsian.FilteredLine.arithmetic_iff_connection
#print axioms ZilberPink.Fuchsian.FilteredLine.arithmetic_iff_connection
#check ZilberPink.Fuchsian.Physical.filtered_of_index
#print axioms ZilberPink.Fuchsian.Physical.filtered_of_index
#check ZilberPink.Fuchsian.Physical.moving_of_index
#print axioms ZilberPink.Fuchsian.Physical.moving_of_index
#check ZilberPink.Fuchsian.Physical.filtered_rank_two
#print axioms ZilberPink.Fuchsian.Physical.filtered_rank_two
#check ZilberPink.Fuchsian.Retract.of_regular
#print axioms ZilberPink.Fuchsian.Retract.of_regular
#check ZilberPink.Fuchsian.ArithmeticConnection.retract
#print axioms ZilberPink.Fuchsian.ArithmeticConnection.retract
#check ZilberPink.Fuchsian.ArithmeticConnection.presentation
#print axioms ZilberPink.Fuchsian.ArithmeticConnection.presentation
#check ZilberPink.Fuchsian.Physical.moving_of_original_index
#print axioms ZilberPink.Fuchsian.Physical.moving_of_original_index
#check ZilberPink.Fuchsian.Physical.both_of_original_index
#print axioms ZilberPink.Fuchsian.Physical.both_of_original_index
#check ZilberPink.Coordinates.ProjectiveModel.StableOverAlgebraics.partial_image_equation
#print axioms ZilberPink.Coordinates.ProjectiveModel.StableOverAlgebraics.partial_image_equation
#check ZilberPink.Coordinates.Variation.LocalHodgeQuotient.of_pointwise
#print axioms ZilberPink.Coordinates.Variation.LocalHodgeQuotient.of_pointwise
#check ZilberPink.Legendre.IsogenyHeight.moving_correspondence
#print axioms ZilberPink.Legendre.IsogenyHeight.moving_correspondence
#check ZilberPink.Legendre.IsogenyHeight.ellipticSum_cost_of_frozen
#print axioms ZilberPink.Legendre.IsogenyHeight.ellipticSum_cost_of_frozen
#check ZilberPink.Legendre.IsogenyHeight.ellipticSum_subvariety_bases
#print axioms ZilberPink.Legendre.IsogenyHeight.ellipticSum_subvariety_bases
#check ZilberPink.Legendre.IsogenyHeight.ellipticSum_full_bases
#print axioms ZilberPink.Legendre.IsogenyHeight.ellipticSum_full_bases
#check ZilberPink.Legendre.IsogenyHeight.optimalHeightBound_of_relative_dimension
#print axioms ZilberPink.Legendre.IsogenyHeight.optimalHeightBound_of_relative_dimension
#check ZilberPink.Legendre.IsogenyHeight.ellipticSum_numerical_height
#print axioms ZilberPink.Legendre.IsogenyHeight.ellipticSum_numerical_height
#check ZilberPink.Legendre.IsogenyHeight.FrozenMatchBits.witnesses
#print axioms ZilberPink.Legendre.IsogenyHeight.FrozenMatchBits.witnesses
#check ZilberPink.Legendre.IsogenyHeight.ellipticSum_finite_descent_of_bits
#print axioms ZilberPink.Legendre.IsogenyHeight.ellipticSum_finite_descent_of_bits
#check ZilberPink.Fuchsian.BoundaryFamily.Data.Regular.branch
#print axioms ZilberPink.Fuchsian.BoundaryFamily.Data.Regular.branch
#check ZilberPink.Fuchsian.BoundaryFamily.Reach.gram
#print axioms ZilberPink.Fuchsian.BoundaryFamily.Reach.gram
#check ZilberPink.Fuchsian.BoundaryFamily.Reach.isotropic
#print axioms ZilberPink.Fuchsian.BoundaryFamily.Reach.isotropic
#check ZilberPink.Fuchsian.BoundaryFamily.betti_change
#print axioms ZilberPink.Fuchsian.BoundaryFamily.betti_change
#check ZilberPink.Fuchsian.BoundaryFamily.central_polar
#print axioms ZilberPink.Fuchsian.BoundaryFamily.central_polar
#check ZilberPink.Fuchsian.BoundaryFamily.Data.Regular.compact
#print axioms ZilberPink.Fuchsian.BoundaryFamily.Data.Regular.compact
#check ZilberPink.Fuchsian.BoundaryFamily.constant_returns
#print axioms ZilberPink.Fuchsian.BoundaryFamily.constant_returns
#check ZilberPink.Fuchsian.BoundaryFamily.Data.Regular.comparison
#print axioms ZilberPink.Fuchsian.BoundaryFamily.Data.Regular.comparison
#check ZilberPink.Fuchsian.BoundaryFamily.Motion.exists_links
#print axioms ZilberPink.Fuchsian.BoundaryFamily.Motion.exists_links
#check ZilberPink.Fuchsian.BoundaryFamily.nilpotent_fixed
#print axioms ZilberPink.Fuchsian.BoundaryFamily.nilpotent_fixed
#check ZilberPink.Fuchsian.BoundaryFamily.ramified_pencil
#print axioms ZilberPink.Fuchsian.BoundaryFamily.ramified_pencil
#check ZilberPink.Fuchsian.BoundaryFamily.cyclic_mark
#print axioms ZilberPink.Fuchsian.BoundaryFamily.cyclic_mark
#check ZilberPink.Fuchsian.BoundaryFamily.central_pencil
#print axioms ZilberPink.Fuchsian.BoundaryFamily.central_pencil
#check ZilberPink.Fuchsian.BoundaryFamily.EndTest.local_polar
#print axioms ZilberPink.Fuchsian.BoundaryFamily.EndTest.local_polar
#check ZilberPink.Fuchsian.BoundaryFamily.TestedEnds.global_polar
#print axioms ZilberPink.Fuchsian.BoundaryFamily.TestedEnds.global_polar
#check ZilberPink.Fuchsian.BoundaryFamily.logGauge_equation
#print axioms ZilberPink.Fuchsian.BoundaryFamily.logGauge_equation
#check ZilberPink.Fuchsian.BoundaryFamily.Normal.exists_comparison
#print axioms ZilberPink.Fuchsian.BoundaryFamily.Normal.exists_comparison
#check ZilberPink.Fuchsian.BoundaryFamily.exists_residue_polynomials
#print axioms ZilberPink.Fuchsian.BoundaryFamily.exists_residue_polynomials
#check ZilberPink.Fuchsian.BoundaryFamily.cyclic_comparison
#print axioms ZilberPink.Fuchsian.BoundaryFamily.cyclic_comparison
#check ZilberPink.Coordinates.BoundaryPositivity.eventually_polarized
#print axioms ZilberPink.Coordinates.BoundaryPositivity.eventually_polarized
#check ZilberPink.Coordinates.BoundaryPositivity.compact_propagation
#print axioms ZilberPink.Coordinates.BoundaryPositivity.compact_propagation
#check ZilberPink.Coordinates.BoundaryPositivity.weighted_limit
#print axioms ZilberPink.Coordinates.BoundaryPositivity.weighted_limit
#check ZilberPink.Coordinates.BoundaryPositivity.flag_limit
#print axioms ZilberPink.Coordinates.BoundaryPositivity.flag_limit
#check ZilberPink.Coordinates.BoundaryPositivity.restore_limit
#print axioms ZilberPink.Coordinates.BoundaryPositivity.restore_limit
#check ZilberPink.Coordinates.BoundaryPositivity.polarized_limit
#print axioms ZilberPink.Coordinates.BoundaryPositivity.polarized_limit
#check ZilberPink.Coordinates.BoundaryPositivity.analytic_radius
#print axioms ZilberPink.Coordinates.BoundaryPositivity.analytic_radius
#check ZilberPink.Coordinates.BoundaryPositivity.logDisk_radius
#print axioms ZilberPink.Coordinates.BoundaryPositivity.logDisk_radius
#check ZilberPink.Coordinates.BoundaryPositivity.zero_extension
#print axioms ZilberPink.Coordinates.BoundaryPositivity.zero_extension
#check ZilberPink.Coordinates.BoundaryPositivity.nilpotent_orbit
#print axioms ZilberPink.Coordinates.BoundaryPositivity.nilpotent_orbit
#check ZilberPink.Coordinates.BoundaryPositivity.removable_isomorphism
#print axioms ZilberPink.Coordinates.BoundaryPositivity.removable_isomorphism
#check ZilberPink.Coordinates.BoundaryPositivity.Comparisons.residue_gauge
#print axioms ZilberPink.Coordinates.BoundaryPositivity.Comparisons.residue_gauge
#check ZilberPink.Coordinates.BoundaryPositivity.weight_eq_level
#print axioms ZilberPink.Coordinates.BoundaryPositivity.weight_eq_level
#check ZilberPink.Coordinates.BoundaryPositivity.Comparisons.positive
#print axioms ZilberPink.Coordinates.BoundaryPositivity.Comparisons.positive
#check ZilberPink.Coordinates.BoundaryPositivity.exists_marked_comparisons
#print axioms ZilberPink.Coordinates.BoundaryPositivity.exists_marked_comparisons
#check ZilberPink.Coordinates.BoundaryPositivity.stratum_regular
#print axioms ZilberPink.Coordinates.BoundaryPositivity.stratum_regular
#check ZilberPink.Coordinates.BoundaryPositivity.Comparisons.positive_on_leaf
#print axioms ZilberPink.Coordinates.BoundaryPositivity.Comparisons.positive_on_leaf
#print ZilberPink.Coordinates.Variation.IsElliptic
#print ZilberPink.Fuchsian.FilteredLine.SectionJets.FiniteSampleRatios
#print ZilberPink.Fuchsian.Infinitesimal.Framed
#print ZilberPink.Fuchsian.Infinitesimal.Solution
#print ZilberPink.Fuchsian.Infinitesimal.returnMatrix
#print ZilberPink.Fuchsian.Infinitesimal.LoopTests
#print ZilberPink.Fuchsian.Infinitesimal.MovingTests
#print ZilberPink.Fuchsian.Infinitesimal.Witness
#print ZilberPink.Fuchsian.Infinitesimal.ResidualZero
#print ZilberPink.Fuchsian.Infinitesimal.Equations.OnProfile
#print ZilberPink.Fuchsian.Infinitesimal.Equations.tangentMap
#print ZilberPink.Fuchsian.Infinitesimal.Equations.polynomialChart
#print ZilberPink.Fuchsian.Infinitesimal.Equations.returns
#print ZilberPink.Fuchsian.Infinitesimal.Equations.Projected
#print ZilberPink.Fuchsian.Infinitesimal.Equations.levelClosure
#print ZilberPink.Fuchsian.Infinitesimal.Equations.ArithmeticLeaves
#print ZilberPink.ConstantRank.ProductChart
#print ZilberPink.ConstantRank.ImageChart
#check ZilberPink.Coordinates.Variation.IsElliptic.finiteOptima_pair
#print axioms ZilberPink.Coordinates.Variation.IsElliptic.finiteOptima_pair
#check ZilberPink.Coordinates.Variation.IsElliptic.zilberPink_pair
#print axioms ZilberPink.Coordinates.Variation.IsElliptic.zilberPink_pair
#check ZilberPink.Coordinates.Variation.IsElliptic.factored_pair
#print axioms ZilberPink.Coordinates.Variation.IsElliptic.factored_pair
#check ZilberPink.Legendre.Factors.ellipticSum_finite_optima
#print axioms ZilberPink.Legendre.Factors.ellipticSum_finite_optima
#check ZilberPink.Legendre.Factors.ellipticSum_zilberPink
#print axioms ZilberPink.Legendre.Factors.ellipticSum_zilberPink
#check ZilberPink.Legendre.Factors.ellipticSum_finite_cm_divisors
#print axioms ZilberPink.Legendre.Factors.ellipticSum_finite_cm_divisors
#check ZilberPink.Legendre.Factors.ellipticSum_finite_cm_on_curve
#print axioms ZilberPink.Legendre.Factors.ellipticSum_finite_cm_on_curve
#check ZilberPink.Legendre.Factors.PointDecomposable.zilberPink_of_domain_le_two
#print axioms ZilberPink.Legendre.Factors.PointDecomposable.zilberPink_of_domain_le_two
#check ZilberPink.Legendre.Factors.finite_optima_of_point_decompositions
#print axioms ZilberPink.Legendre.Factors.finite_optima_of_point_decompositions
#check ZilberPink.Fuchsian.FilteredLine.SectionJets.arithmetic_iff_sampleRatios
#print axioms ZilberPink.Fuchsian.FilteredLine.SectionJets.arithmetic_iff_sampleRatios
#check ZilberPink.Fuchsian.FilteredLine.SectionJets.exists_sample_bound
#print axioms ZilberPink.Fuchsian.FilteredLine.SectionJets.exists_sample_bound
#check ZilberPink.Fuchsian.FilteredLine.SectionJets.arithmetic_iff_finiteSampleRatios
#print axioms ZilberPink.Fuchsian.FilteredLine.SectionJets.arithmetic_iff_finiteSampleRatios
#check ZilberPink.Fuchsian.Infinitesimal.Solution.numerator
#print axioms ZilberPink.Fuchsian.Infinitesimal.Solution.numerator
#check ZilberPink.Fuchsian.Infinitesimal.Witness.unique
#print axioms ZilberPink.Fuchsian.Infinitesimal.Witness.unique
#check ZilberPink.Fuchsian.Infinitesimal.Witness.algebraic
#print axioms ZilberPink.Fuchsian.Infinitesimal.Witness.algebraic
#check ZilberPink.Fuchsian.Infinitesimal.framed_iff_algebraic
#print axioms ZilberPink.Fuchsian.Infinitesimal.framed_iff_algebraic
#check ZilberPink.Fuchsian.Infinitesimal.testMatrix_injective
#print axioms ZilberPink.Fuchsian.Infinitesimal.testMatrix_injective
#check ZilberPink.Fuchsian.Infinitesimal.framed_iff_residual
#print axioms ZilberPink.Fuchsian.Infinitesimal.framed_iff_residual
#check ZilberPink.Fuchsian.Infinitesimal.Family.monodromy_iff_polynomials
#print axioms ZilberPink.Fuchsian.Infinitesimal.Family.monodromy_iff_polynomials
#check ZilberPink.Fuchsian.Infinitesimal.Equations.framed_iff_polynomials
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.framed_iff_polynomials
#check ZilberPink.Fuchsian.Infinitesimal.Equations.exists_polynomial_kernel
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.exists_polynomial_kernel
#check ZilberPink.Fuchsian.Infinitesimal.Equations.moving_kernel
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.moving_kernel
#check ZilberPink.Fuchsian.Infinitesimal.Equations.stratum_leaves
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.stratum_leaves
#check ZilberPink.Fuchsian.Infinitesimal.Equations.chart_conditions
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.chart_conditions
#check ZilberPink.Fuchsian.Infinitesimal.Equations.regular_tangent
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.regular_tangent
#check ZilberPink.Fuchsian.Infinitesimal.Equations.projected_leaves
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.projected_leaves
#check ZilberPink.Fuchsian.Infinitesimal.Equations.FramedSlice.closure_eq
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.FramedSlice.closure_eq
#check ZilberPink.Fuchsian.Infinitesimal.Equations.FramedSlice.separated
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.FramedSlice.separated
#check ZilberPink.Fuchsian.Infinitesimal.Equations.monodromy_leaves
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.monodromy_leaves
#check ZilberPink.Fuchsian.Infinitesimal.Equations.packet_algebraic
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.packet_algebraic
#check ZilberPink.Fuchsian.Infinitesimal.Equations.exists_presentation
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.exists_presentation
#check ZilberPink.Fuchsian.Infinitesimal.Equations.variation_leaves
#print axioms ZilberPink.Fuchsian.Infinitesimal.Equations.variation_leaves
#check ZilberPink.ConstantRank.prescribed
#print axioms ZilberPink.ConstantRank.prescribed
#check ZilberPink.ConstantRank.ProductChart.image
#print axioms ZilberPink.ConstantRank.ProductChart.image
#check ZilberPink.Coordinates.ArithmeticKernel.Regular.projector
#print axioms ZilberPink.Coordinates.ArithmeticKernel.Regular.projector
#check ZilberPink.Coordinates.ArithmeticKernel.Regular.projection
#print axioms ZilberPink.Coordinates.ArithmeticKernel.Regular.projection
#check ZilberPink.Fuchsian.Infinitesimal.exists_jet
#print axioms ZilberPink.Fuchsian.Infinitesimal.exists_jet
#check ZilberPink.Fuchsian.Infinitesimal.jet_return
#print axioms ZilberPink.Fuchsian.Infinitesimal.jet_return
#check ZilberPink.Fuchsian.Infinitesimal.loopCriterion_iff_global
#print axioms ZilberPink.Fuchsian.Infinitesimal.loopCriterion_iff_global
#check ZilberPink.Fuchsian.Infinitesimal.framed_iff_loopCriterion
#print axioms ZilberPink.Fuchsian.Infinitesimal.framed_iff_loopCriterion
#check ZilberPink.Fuchsian.Infinitesimal.exists_family_fundamental
#print axioms ZilberPink.Fuchsian.Infinitesimal.exists_family_fundamental
#check ZilberPink.Fuchsian.Infinitesimal.exists_branches
#print axioms ZilberPink.Fuchsian.Infinitesimal.exists_branches
#check ZilberPink.Fuchsian.Infinitesimal.Branches.firstJet
#print axioms ZilberPink.Fuchsian.Infinitesimal.Branches.firstJet
#check ZilberPink.Fuchsian.Infinitesimal.returnMatrix_homotopic
#print axioms ZilberPink.Fuchsian.Infinitesimal.returnMatrix_homotopic
#check ZilberPink.Fuchsian.Infinitesimal.analytic_framedReturn
#print axioms ZilberPink.Fuchsian.Infinitesimal.analytic_framedReturn
#check ZilberPink.Fuchsian.Infinitesimal.framedReturn_derivative
#print axioms ZilberPink.Fuchsian.Infinitesimal.framedReturn_derivative
#check ZilberPink.Fuchsian.Infinitesimal.framed_iff_derivative
#print axioms ZilberPink.Fuchsian.Infinitesimal.framed_iff_derivative
#check ZilberPink.Fuchsian.Infinitesimal.LoopTests.kernel
#print axioms ZilberPink.Fuchsian.Infinitesimal.LoopTests.kernel
#check ZilberPink.Fuchsian.Infinitesimal.Generates.moving
#print axioms ZilberPink.Fuchsian.Infinitesimal.Generates.moving
#check ZilberPink.Fuchsian.Infinitesimal.exists_moving_tests
#print axioms ZilberPink.Fuchsian.Infinitesimal.exists_moving_tests
#check ZilberPink.Fuchsian.Infinitesimal.MovingTests.kernel
#print axioms ZilberPink.Fuchsian.Infinitesimal.MovingTests.kernel
#check ZilberPink.Fuchsian.Infinitesimal.MovingTests.translated_paths
#print axioms ZilberPink.Fuchsian.Infinitesimal.MovingTests.translated_paths
#check ZilberPink.Fuchsian.Infinitesimal.MovingTests.mark_kernel
#print axioms ZilberPink.Fuchsian.Infinitesimal.MovingTests.mark_kernel
#check ZilberPink.Fuchsian.Infinitesimal.exists_moving_mark_tests
#print axioms ZilberPink.Fuchsian.Infinitesimal.exists_moving_mark_tests
#check ZilberPink.Fuchsian.Infinitesimal.MovingTests.marked
#print axioms ZilberPink.Fuchsian.Infinitesimal.MovingTests.marked
#check ZilberPink.Fuchsian.Realization.returnMatrix_eq_betti
#print axioms ZilberPink.Fuchsian.Realization.returnMatrix_eq_betti
#check ZilberPink.Fuchsian.Infinitesimal.Generates.intertwines_iff_horizontal
#print axioms ZilberPink.Fuchsian.Infinitesimal.Generates.intertwines_iff_horizontal
#check ZilberPink.Fuchsian.Infinitesimal.Generates.return_eq_iff_comparison
#print axioms ZilberPink.Fuchsian.Infinitesimal.Generates.return_eq_iff_comparison
#check ZilberPink.Fuchsian.Infinitesimal.Generates.return_eq_iff_regular
#print axioms ZilberPink.Fuchsian.Infinitesimal.Generates.return_eq_iff_regular
#print ZilberPink.Legendre.Andre.j
#print ZilberPink.Legendre.Andre.singular
#print ZilberPink.Legendre.Andre.ContainsSpecial
#print ZilberPink.Legendre.Andre.CMZeros
#print ZilberPink.RatioLog.Bounded
#print ZilberPink.Fuchsian.FilteredLine.SectionJets.BettiVector
#check ZilberPink.Legendre.PeriodSquare.zilberPink
#print axioms ZilberPink.Legendre.PeriodSquare.zilberPink
#check ZilberPink.Legendre.PeriodSquare.finiteOptima
#print axioms ZilberPink.Legendre.PeriodSquare.finiteOptima
#check ZilberPink.Legendre.PeriodSquare.factored_pullback
#print axioms ZilberPink.Legendre.PeriodSquare.factored_pullback
#check ZilberPink.Legendre.PeriodSquare.ordered_factor_pullback
#print axioms ZilberPink.Legendre.PeriodSquare.ordered_factor_pullback
#check ZilberPink.Legendre.PeriodSquare.arithmeticCurves
#print axioms ZilberPink.Legendre.PeriodSquare.arithmeticCurves
#check ZilberPink.Legendre.PeriodSquare.finite_simultaneous
#print axioms ZilberPink.Legendre.PeriodSquare.finite_simultaneous
#check ZilberPink.Legendre.PeriodSquare.infinite_iff_specialCurve
#print axioms ZilberPink.Legendre.PeriodSquare.infinite_iff_specialCurve
#check ZilberPink.Legendre.PeriodSquare.dense_CM_iff_special
#print axioms ZilberPink.Legendre.PeriodSquare.dense_CM_iff_special
#check ZilberPink.Legendre.Dilation.half_finite
#print axioms ZilberPink.Legendre.Dilation.half_finite
#check ZilberPink.Legendre.Dilation.moving_finite_with_center
#print axioms ZilberPink.Legendre.Dilation.moving_finite_with_center
#check ZilberPink.Legendre.Andre.infinite_iff_containsSpecial
#print axioms ZilberPink.Legendre.Andre.infinite_iff_containsSpecial
#check ZilberPink.Legendre.Factors.standard_power_dense_CM_iff
#print axioms ZilberPink.Legendre.Factors.standard_power_dense_CM_iff
#check ZilberPink.Legendre.Factors.standard_power_dense_CM
#print axioms ZilberPink.Legendre.Factors.standard_power_dense_CM
#check ZilberPink.Legendre.Factors.Parameters.zilberPink_of_domain_le_two
#print axioms ZilberPink.Legendre.Factors.Parameters.zilberPink_of_domain_le_two
#check ZilberPink.Legendre.Factors.Parameters.finite_cm_divisors
#print axioms ZilberPink.Legendre.Factors.Parameters.finite_cm_divisors
#check ZilberPink.Schneider.separation
#print axioms ZilberPink.Schneider.separation
#check ZilberPink.Schneider.transcendental
#print axioms ZilberPink.Schneider.transcendental
#check ZilberPink.Schneider.degreeGap
#print axioms ZilberPink.Schneider.degreeGap
#check ZilberPink.Schneider.ellipticEstimate
#print axioms ZilberPink.Schneider.ellipticEstimate
#check ZilberPink.Schneider.multiplicity_bound
#print axioms ZilberPink.Schneider.multiplicity_bound
#check ZilberPink.Coordinates.Variation.MonodromySplit.exists_adjoint_intertwiner
#print axioms ZilberPink.Coordinates.Variation.MonodromySplit.exists_adjoint_intertwiner
#check ZilberPink.Coordinates.Variation.MonodromySplit.correct_global_bracket
#print axioms ZilberPink.Coordinates.Variation.MonodromySplit.correct_global_bracket
#check ZilberPink.Fuchsian.FilteredLine.Presents.iso_iff_vector
#print axioms ZilberPink.Fuchsian.FilteredLine.Presents.iso_iff_vector
#check ZilberPink.Fuchsian.FilteredLine.Presents.arithmetic_iff_vectorData
#print axioms ZilberPink.Fuchsian.FilteredLine.Presents.arithmetic_iff_vectorData
#check ZilberPink.Fuchsian.FilteredLine.SectionJets.arithmetic_iff_vector_sample
#print axioms ZilberPink.Fuchsian.FilteredLine.SectionJets.arithmetic_iff_vector_sample
#check ZilberPink.Coordinates.PlaneBundle.Atlas.Splitting.twisted_iff
#print axioms ZilberPink.Coordinates.PlaneBundle.Atlas.Splitting.twisted_iff
#check ZilberPink.Fuchsian.FilteredLine.SectionJets.first_betti
#print axioms ZilberPink.Fuchsian.FilteredLine.SectionJets.first_betti
#check ZilberPink.Fuchsian.FilteredLine.SectionJets.bettiSpace_eq
#print axioms ZilberPink.Fuchsian.FilteredLine.SectionJets.bettiSpace_eq
#check ZilberPink.Fuchsian.FilteredLine.SectionJets.comparison_of_space_le
#print axioms ZilberPink.Fuchsian.FilteredLine.SectionJets.comparison_of_space_le
#check ZilberPink.Fuchsian.FilteredLine.SectionJets.System.arithmetic_iff_sample
#print axioms ZilberPink.Fuchsian.FilteredLine.SectionJets.System.arithmetic_iff_sample
#check ZilberPink.Fuchsian.FilteredLine.SectionJets.arithmetic_iff_betti
#print axioms ZilberPink.Fuchsian.FilteredLine.SectionJets.arithmetic_iff_betti
#check ZilberPink.Fuchsian.FilteredLine.SectionJets.arithmetic_iff_betti_sample
#print axioms ZilberPink.Fuchsian.FilteredLine.SectionJets.arithmetic_iff_betti_sample
#print ZilberPink.Fuchsian.FilteredLine.ComparisonBound
#print ZilberPink.Fuchsian.FilteredLine.Identities
#print ZilberPink.Fuchsian.FilteredLine.PolyTest
#print ZilberPink.Fuchsian.FilteredLine.PolynomialIso
#print ZilberPink.Fuchsian.FilteredLine.gaugeBound
#print ZilberPink.Fuchsian.FilteredLine.nodes
#print ZilberPink.Fuchsian.FilteredLine.LineJet.JointRatios
#print ZilberPink.Legendre.CuspFace.NonCMSeparation
#check ZilberPink.Legendre.CuspFace.alternative
#print axioms ZilberPink.Legendre.CuspFace.alternative
#check ZilberPink.Legendre.PeriodSquare.zilberPink_of_singular_limits
#print axioms ZilberPink.Legendre.PeriodSquare.zilberPink_of_singular_limits
#check ZilberPink.Legendre.PeriodSquare.zilberPink_of_polynomials
#print axioms ZilberPink.Legendre.PeriodSquare.zilberPink_of_polynomials
#check ZilberPink.Legendre.PeriodSquare.zilberPink_of_nonCMSeparation
#print axioms ZilberPink.Legendre.PeriodSquare.zilberPink_of_nonCMSeparation
#check ZilberPink.Fuchsian.FilteredLine.arithmetic_iff_bounded_gauge
#print axioms ZilberPink.Fuchsian.FilteredLine.arithmetic_iff_bounded_gauge
#check ZilberPink.Fuchsian.FilteredLine.arithmetic_iff_polynomial_test
#print axioms ZilberPink.Fuchsian.FilteredLine.arithmetic_iff_polynomial_test
#check ZilberPink.Fuchsian.FilteredLine.polynomial_descent
#print axioms ZilberPink.Fuchsian.FilteredLine.polynomial_descent
#check ZilberPink.Fuchsian.FilteredLine.poly_iff_nodes
#print axioms ZilberPink.Fuchsian.FilteredLine.poly_iff_nodes
#check ZilberPink.Coordinates.Variation.MonodromySplit.le_flatIdeal_iff
#print axioms ZilberPink.Coordinates.Variation.MonodromySplit.le_flatIdeal_iff
#check ZilberPink.Coordinates.Variation.MonodromySplit.flatIdeal_eq_bot_of_rational_factors
#print axioms ZilberPink.Coordinates.Variation.MonodromySplit.flatIdeal_eq_bot_of_rational_factors
#check ZilberPink.Coordinates.Variation.MonodromySplit.bounded_orbit_invisible
#print axioms ZilberPink.Coordinates.Variation.MonodromySplit.bounded_orbit_invisible
#check ZilberPink.Coordinates.Variation.MonodromySplit.ideal_algebraic
#print axioms ZilberPink.Coordinates.Variation.MonodromySplit.ideal_algebraic
#check ZilberPink.Coordinates.Variation.MonodromySplit.finite_conjugates_invisible
#print axioms ZilberPink.Coordinates.Variation.MonodromySplit.finite_conjugates_invisible
#check ZilberPink.Coordinates.LogDegree.removable_horizontal
#print axioms ZilberPink.Coordinates.LogDegree.removable_horizontal
#check ZilberPink.Coordinates.LogDegree.NormalSplit.conjugate
#print axioms ZilberPink.Coordinates.LogDegree.NormalSplit.conjugate
#check ZilberPink.Coordinates.LogDegree.NormalSplit.comparison_bound
#print axioms ZilberPink.Coordinates.LogDegree.NormalSplit.comparison_bound
#check ZilberPink.Coordinates.PlaneVariation.Global.split_horizontal_conjugate
#print axioms ZilberPink.Coordinates.PlaneVariation.Global.split_horizontal_conjugate
#check ZilberPink.Coordinates.PlaneVariation.Global.bounded_horizontal_conjugate
#print axioms ZilberPink.Coordinates.PlaneVariation.Global.bounded_horizontal_conjugate
#check ZilberPink.Fuchsian.FilteredLine.exists_comparison_frame
#print axioms ZilberPink.Fuchsian.FilteredLine.exists_comparison_frame
#check ZilberPink.Fuchsian.FilteredLine.exists_comparison_bound
#print axioms ZilberPink.Fuchsian.FilteredLine.exists_comparison_bound
#check ZilberPink.Fuchsian.FilteredLine.Presents.killing_det_ne
#print axioms ZilberPink.Fuchsian.FilteredLine.Presents.killing_det_ne
#check ZilberPink.Fuchsian.FilteredLine.Presents.germs_iff_killing_ratios
#print axioms ZilberPink.Fuchsian.FilteredLine.Presents.germs_iff_killing_ratios
#check ZilberPink.Fuchsian.FilteredLine.Presents.arithmetic_iff_killing_ratios
#print axioms ZilberPink.Fuchsian.FilteredLine.Presents.arithmetic_iff_killing_ratios
#check ZilberPink.Fuchsian.FilteredLine.arithmetic_iff_finite_killing_ratios
#print axioms ZilberPink.Fuchsian.FilteredLine.arithmetic_iff_finite_killing_ratios
#check ZilberPink.Fuchsian.FilteredLine.Presents.rigidAt_iff_off
#print axioms ZilberPink.Fuchsian.FilteredLine.Presents.rigidAt_iff_off
#check ZilberPink.Fuchsian.FilteredLine.killing_test_of_flatIdeal
#print axioms ZilberPink.Fuchsian.FilteredLine.killing_test_of_flatIdeal
#check ZilberPink.Fuchsian.FilteredLine.LineJet.Flow.flat_of_presents
#print axioms ZilberPink.Fuchsian.FilteredLine.LineJet.Flow.flat_of_presents
#check ZilberPink.Fuchsian.FilteredLine.LineJet.Flow.Flat.acted
#print axioms ZilberPink.Fuchsian.FilteredLine.LineJet.Flow.Flat.acted
#check ZilberPink.Fuchsian.FilteredLine.LineJet.exists_bracket_scale
#print axioms ZilberPink.Fuchsian.FilteredLine.LineJet.exists_bracket_scale
#check ZilberPink.Fuchsian.FilteredLine.LineJet.Flow.upper_of_jets
#print axioms ZilberPink.Fuchsian.FilteredLine.LineJet.Flow.upper_of_jets
#check ZilberPink.Fuchsian.FilteredLine.Presents.germ_of_jointRatios
#print axioms ZilberPink.Fuchsian.FilteredLine.Presents.germ_of_jointRatios
#check ZilberPink.Fuchsian.FilteredLine.LineJet.JointRatios.of_germ
#print axioms ZilberPink.Fuchsian.FilteredLine.LineJet.JointRatios.of_germ
#check ZilberPink.Fuchsian.FilteredLine.ArithmeticModel.jointRatios
#print axioms ZilberPink.Fuchsian.FilteredLine.ArithmeticModel.jointRatios
#check ZilberPink.Fuchsian.FilteredLine.Presents.arithmetic_iff_jointRatios
#print axioms ZilberPink.Fuchsian.FilteredLine.Presents.arithmetic_iff_jointRatios
#check ZilberPink.Fuchsian.FilteredLine.LineJet.exists_length
#print axioms ZilberPink.Fuchsian.FilteredLine.LineJet.exists_length
#check ZilberPink.Fuchsian.FilteredLine.LineJet.uniform_short_iff
#print axioms ZilberPink.Fuchsian.FilteredLine.LineJet.uniform_short_iff
#check ZilberPink.Fuchsian.FilteredLine.arithmetic_iff_shortRatios
#print axioms ZilberPink.Fuchsian.FilteredLine.arithmetic_iff_shortRatios
#check ZilberPink.OrbitDescent.exists_span_bound
#print axioms ZilberPink.OrbitDescent.exists_span_bound
#check ZilberPink.OrbitDescent.exists_power_bound
#print axioms ZilberPink.OrbitDescent.exists_power_bound
#check ZilberPink.OrbitDescent.exists_list_bound
#print axioms ZilberPink.OrbitDescent.exists_list_bound
#check ZilberPink.Fuchsian.FilteredLine.LineJet.uniform_finite_iff
#print axioms ZilberPink.Fuchsian.FilteredLine.LineJet.uniform_finite_iff
#check ZilberPink.Fuchsian.FilteredLine.arithmetic_iff_finiteRatios
#print axioms ZilberPink.Fuchsian.FilteredLine.arithmetic_iff_finiteRatios
#print ZilberPink.Fuchsian.FilteredLine.Data
#print ZilberPink.Fuchsian.FilteredLine.bracket
#print ZilberPink.Fuchsian.FilteredLine.upper
#print ZilberPink.Fuchsian.FilteredLine.Arrow
#print ZilberPink.Fuchsian.FilteredLine.Iso
#print ZilberPink.Fuchsian.FilteredLine.Presents
#print ZilberPink.Fuchsian.FilteredLine.Source
#print ZilberPink.Fuchsian.FilteredLine.HasSource
#print ZilberPink.Fuchsian.FilteredLine.ArithmeticModel
#print ZilberPink.Fuchsian.FilteredLine.CountableOrbit
#print ZilberPink.Fuchsian.FilteredLine.BoundedFrame
#print ZilberPink.Fuchsian.FilteredLine.ArithmeticFits
#print ZilberPink.Fuchsian.FilteredLine.ArithmeticBounded
#print ZilberPink.Fuchsian.FilteredLine.IndependentAt
#print ZilberPink.Fuchsian.FilteredLine.Germ
#print ZilberPink.Fuchsian.FilteredLine.RigidAt
#print ZilberPink.Fuchsian.FilteredLine.JetTest
#print ZilberPink.Coordinates.GaugeDescent.Independent
#print ZilberPink.Coordinates.PlaneVariation.operationBound
#print ZilberPink.Coordinates.Variation.MonodromySplit.VisibleFactors
#check ZilberPink.Fuchsian.FilteredLine.bounded_iff_one
#print axioms ZilberPink.Fuchsian.FilteredLine.bounded_iff_one
#check ZilberPink.Fuchsian.FilteredLine.arithmetic_test_of_flatIdeal
#print axioms ZilberPink.Fuchsian.FilteredLine.arithmetic_test_of_flatIdeal
#check ZilberPink.Fuchsian.FilteredLine.Presents.arithmetic_iff
#print axioms ZilberPink.Fuchsian.FilteredLine.Presents.arithmetic_iff
#check ZilberPink.Fuchsian.FilteredLine.arithmeticModel_iff_countable
#print axioms ZilberPink.Fuchsian.FilteredLine.arithmeticModel_iff_countable
#check ZilberPink.Fuchsian.FilteredLine.arithmeticModel_iff_invariant
#print axioms ZilberPink.Fuchsian.FilteredLine.arithmeticModel_iff_invariant
#check ZilberPink.Fuchsian.FilteredLine.Presents.one_germ_iff
#print axioms ZilberPink.Fuchsian.FilteredLine.Presents.one_germ_iff
#check ZilberPink.Fuchsian.FilteredLine.one_test
#print axioms ZilberPink.Fuchsian.FilteredLine.one_test
#check ZilberPink.Fuchsian.FilteredLine.Presents.local_arithmetic_iff
#print axioms ZilberPink.Fuchsian.FilteredLine.Presents.local_arithmetic_iff
#check ZilberPink.Fuchsian.FilteredLine.stratified_compare
#print axioms ZilberPink.Fuchsian.FilteredLine.stratified_compare
#check ZilberPink.Fuchsian.FilteredLine.finite_representatives
#print axioms ZilberPink.Fuchsian.FilteredLine.finite_representatives
#check ZilberPink.Fuchsian.FilteredLine.model_iff_conjugate_sources
#print axioms ZilberPink.Fuchsian.FilteredLine.model_iff_conjugate_sources
#check ZilberPink.Fuchsian.FilteredLine.Presents.change
#print axioms ZilberPink.Fuchsian.FilteredLine.Presents.change
#check ZilberPink.Fuchsian.FilteredLine.moving_arithmetic_iff
#print axioms ZilberPink.Fuchsian.FilteredLine.moving_arithmetic_iff
#check ZilberPink.Fuchsian.FilteredLine.arithmetic_iff_one
#print axioms ZilberPink.Fuchsian.FilteredLine.arithmetic_iff_one
#check ZilberPink.Fuchsian.FilteredLine.Fits.same_format
#print axioms ZilberPink.Fuchsian.FilteredLine.Fits.same_format
#check ZilberPink.Fuchsian.FilteredLine.finite_jet_iff
#print axioms ZilberPink.Fuchsian.FilteredLine.finite_jet_iff
#check ZilberPink.Fuchsian.FilteredLine.DifferentialTests.Stable.finite_test
#print axioms ZilberPink.Fuchsian.FilteredLine.DifferentialTests.Stable.finite_test
#check ZilberPink.Fuchsian.FilteredLine.UniqueAt.propagate
#print axioms ZilberPink.Fuchsian.FilteredLine.UniqueAt.propagate
#check ZilberPink.Fuchsian.FilteredLine.glue_germs
#print axioms ZilberPink.Fuchsian.FilteredLine.glue_germs
#check ZilberPink.Fuchsian.FilteredLine.rigid_local_iff
#print axioms ZilberPink.Fuchsian.FilteredLine.rigid_local_iff
#check ZilberPink.Fuchsian.FilteredLine.Presents.rigidAt_iff
#print axioms ZilberPink.Fuchsian.FilteredLine.Presents.rigidAt_iff
#check ZilberPink.Fuchsian.FilteredLine.Presents.rigidAt_simple
#print axioms ZilberPink.Fuchsian.FilteredLine.Presents.rigidAt_simple
#check ZilberPink.Fuchsian.DiskFlow.exists_fundamental
#print axioms ZilberPink.Fuchsian.DiskFlow.exists_fundamental
#check ZilberPink.Coordinates.Variation.MonodromySplit.exists_regular_bracket_realization
#print axioms ZilberPink.Coordinates.Variation.MonodromySplit.exists_regular_bracket_realization
#check ZilberPink.Coordinates.Variation.MonodromySplit.flatIdeal_eq_bot_of_unipotents
#print axioms ZilberPink.Coordinates.Variation.MonodromySplit.flatIdeal_eq_bot_of_unipotents
#check ZilberPink.Coordinates.Variation.MonodromySplit.invisible_no_rational_subspace
#print axioms ZilberPink.Coordinates.Variation.MonodromySplit.invisible_no_rational_subspace
#check ZilberPink.Coordinates.GaugeDescent.exists_generic
#print axioms ZilberPink.Coordinates.GaugeDescent.exists_generic
#check ZilberPink.Coordinates.GaugeDescent.independent_many
#print axioms ZilberPink.Coordinates.GaugeDescent.independent_many
#check ZilberPink.Coordinates.GaugeDescent.Generic.invariant
#print axioms ZilberPink.Coordinates.GaugeDescent.Generic.invariant
#check ZilberPink.RatioLog.separation
#print axioms ZilberPink.RatioLog.separation
#check ZilberPink.RatioLog.transcendental
#print axioms ZilberPink.RatioLog.transcendental
#check ZilberPink.RatioLog.separation_approximant
#print axioms ZilberPink.RatioLog.separation_approximant
#check ZilberPink.Legendre.CuspGeneral.Admissible.specialization
#print axioms ZilberPink.Legendre.CuspGeneral.Admissible.specialization
#check ZilberPink.Legendre.CuspGeneral.Admissible.controlled
#print axioms ZilberPink.Legendre.CuspGeneral.Admissible.controlled
#check ZilberPink.Legendre.PeriodSquare.zilberPink_of_cusp_equation
#print axioms ZilberPink.Legendre.PeriodSquare.zilberPink_of_cusp_equation
#check ZilberPink.Coordinates.PlaneVariation.Operation.Preserves.nilphase
#print axioms ZilberPink.Coordinates.PlaneVariation.Operation.Preserves.nilphase
#check ZilberPink.Coordinates.PlaneVariation.Operation.add_weights
#print axioms ZilberPink.Coordinates.PlaneVariation.Operation.add_weights
#check ZilberPink.Coordinates.PlaneVariation.Operation.clears
#print axioms ZilberPink.Coordinates.PlaneVariation.Operation.clears
#check ZilberPink.Coordinates.PlaneVariation.Operation.leading
#print axioms ZilberPink.Coordinates.PlaneVariation.Operation.leading
#check ZilberPink.Coordinates.PlaneVariation.Operation.bounded_split
#print axioms ZilberPink.Coordinates.PlaneVariation.Operation.bounded_split
#check ZilberPink.Coordinates.PlaneFlag.DegreeLE.inverse
#print axioms ZilberPink.Coordinates.PlaneFlag.DegreeLE.inverse
#check ZilberPink.Coordinates.PlaneVariation.Global.simple_transformed
#print axioms ZilberPink.Coordinates.PlaneVariation.Global.simple_transformed
#check ZilberPink.Coordinates.PlaneVariation.Global.bounded_connection
#print axioms ZilberPink.Coordinates.PlaneVariation.Global.bounded_connection
#check ZilberPink.Coordinates.PlaneVariation.Global.bounded_transformed
#print axioms ZilberPink.Coordinates.PlaneVariation.Global.bounded_transformed
#check ZilberPink.Coordinates.PlaneVariation.Global.polynomial_horizontal
#print axioms ZilberPink.Coordinates.PlaneVariation.Global.polynomial_horizontal
#check ZilberPink.Coordinates.PlaneVariation.Global.split_horizontal
#print axioms ZilberPink.Coordinates.PlaneVariation.Global.split_horizontal
#check ZilberPink.Coordinates.PlaneVariation.exists_bounded_frame
#print axioms ZilberPink.Coordinates.PlaneVariation.exists_bounded_frame
#check ZilberPink.Fuchsian.FilteredLine.exists_bounded_presentation
#print axioms ZilberPink.Fuchsian.FilteredLine.exists_bounded_presentation
#check ZilberPink.Coordinates.LogDegree.Fitted.logarithmicEnds
#print axioms ZilberPink.Coordinates.LogDegree.Fitted.logarithmicEnds
#check ZilberPink.Fuchsian.Realization.conjugate_logarithmicEnds
#print axioms ZilberPink.Fuchsian.Realization.conjugate_logarithmicEnds
#check ZilberPink.Fuchsian.Realization.regular_of_logarithmicEnds
#print axioms ZilberPink.Fuchsian.Realization.regular_of_logarithmicEnds
#check ZilberPink.RiemannCover.WeightedPlane.identity
#print axioms ZilberPink.RiemannCover.WeightedPlane.identity
#check ZilberPink.Coordinates.PlaneBundle.Atlas.Splitting.degree_unique
#print axioms ZilberPink.Coordinates.PlaneBundle.Atlas.Splitting.degree_unique
#check ZilberPink.Coordinates.PlaneFlag.LocalFrames.exists_frame
#print axioms ZilberPink.Coordinates.PlaneFlag.LocalFrames.exists_frame
#check ZilberPink.Coordinates.LogDegree.presentation_of_residues
#print axioms ZilberPink.Coordinates.LogDegree.presentation_of_residues
#check ZilberPink.Coordinates.LogDegree.Presentation.bound
#print axioms ZilberPink.Coordinates.LogDegree.Presentation.bound
#check ZilberPink.Coordinates.PlaneVariation.degree_bound
#print axioms ZilberPink.Coordinates.PlaneVariation.degree_bound
#check ZilberPink.Coordinates.Variation.exists_bounded_connection
#print axioms ZilberPink.Coordinates.Variation.exists_bounded_connection
#check ZilberPink.Coordinates.PlaneVariation.flat_map_degrees
#print axioms ZilberPink.Coordinates.PlaneVariation.flat_map_degrees
#check ZilberPink.Coordinates.PlaneVariation.bounded_flat_map
#print axioms ZilberPink.Coordinates.PlaneVariation.bounded_flat_map
#check ZilberPink.Coordinates.FlagDegree.minor_bound
#print axioms ZilberPink.Coordinates.FlagDegree.minor_bound
#check ZilberPink.Coordinates.PlaneVariation.bounded_adaptation
#print axioms ZilberPink.Coordinates.PlaneVariation.bounded_adaptation
#check ZilberPink.Fuchsian.FilteredLine.Presents.rigidAt_iff_visible
#print axioms ZilberPink.Fuchsian.FilteredLine.Presents.rigidAt_iff_visible
#print ZilberPink.Coordinates.PlaneBundle.Atlas
#print ZilberPink.Coordinates.PlaneBundle.Atlas.Frame
#print ZilberPink.Coordinates.PlaneBundle.Atlas.Splitting
#print ZilberPink.Coordinates.GaugeDescent.Stratified
#print ZilberPink.Coordinates.GaugeDescent.CountableClasses
#print ZilberPink.Coordinates.GaugeDescent.Descends
#print ZilberPink.Legendre.CuspBranches.Admissible
#check ZilberPink.Coordinates.Variation.exists_regular_realization
#print axioms ZilberPink.Coordinates.Variation.exists_regular_realization
#check ZilberPink.Coordinates.Variation.exists_adapted_global
#print axioms ZilberPink.Coordinates.Variation.exists_adapted_global
#check ZilberPink.Coordinates.PlaneVariation.Global.realization_polynomial_gauge
#print axioms ZilberPink.Coordinates.PlaneVariation.Global.realization_polynomial_gauge
#check ZilberPink.Coordinates.HodgeMinors.Residue.Puncture.extension_every_branch
#print axioms ZilberPink.Coordinates.HodgeMinors.Residue.Puncture.extension_every_branch
#check ZilberPink.Coordinates.HodgeMinors.Residue.Data.intertwine_phase
#print axioms ZilberPink.Coordinates.HodgeMinors.Residue.Data.intertwine_phase
#check ZilberPink.Coordinates.PlaneBundle.Atlas.exists_frame
#print axioms ZilberPink.Coordinates.PlaneBundle.Atlas.exists_frame
#check ZilberPink.Coordinates.PlaneBundle.Atlas.interpolate
#print axioms ZilberPink.Coordinates.PlaneBundle.Atlas.interpolate
#check ZilberPink.Coordinates.PlaneBundle.Cutoffs.prescribe_basis
#print axioms ZilberPink.Coordinates.PlaneBundle.Cutoffs.prescribe_basis
#check ZilberPink.Coordinates.PlaneBundle.Atlas.exists_splitting
#print axioms ZilberPink.Coordinates.PlaneBundle.Atlas.exists_splitting
#check ZilberPink.Coordinates.GaugeDescent.specialize_tuple
#print axioms ZilberPink.Coordinates.GaugeDescent.specialize_tuple
#check ZilberPink.Coordinates.GaugeDescent.descends_iff_countable
#print axioms ZilberPink.Coordinates.GaugeDescent.descends_iff_countable
#check ZilberPink.Coordinates.GaugeDescent.invariant_of_descends
#print axioms ZilberPink.Coordinates.GaugeDescent.invariant_of_descends
#check ZilberPink.RiemannCover.WeightedPlane.estimate_norm_sharp
#print axioms ZilberPink.RiemannCover.WeightedPlane.estimate_norm_sharp
#check ZilberPink.RiemannCover.CauchySystem.operator_estimate
#print axioms ZilberPink.RiemannCover.CauchySystem.operator_estimate
#check ZilberPink.RiemannCover.CauchySystem.exists_current
#print axioms ZilberPink.RiemannCover.CauchySystem.exists_current
#check ZilberPink.RiemannCover.CauchySystem.Current.analytic_value
#print axioms ZilberPink.RiemannCover.CauchySystem.Current.analytic_value
#check ZilberPink.RiemannCover.CauchySystem.Current.value_change
#print axioms ZilberPink.RiemannCover.CauchySystem.Current.value_change
#check ZilberPink.RiemannCover.CauchySystem.Current.growth
#print axioms ZilberPink.RiemannCover.CauchySystem.Current.growth
#check ZilberPink.Legendre.Factors.arithmetic_match_of_elliptic_tensor
#print axioms ZilberPink.Legendre.Factors.arithmetic_match_of_elliptic_tensor
#check ZilberPink.Legendre.PeriodSquare.zilberPink_of_branches
#print axioms ZilberPink.Legendre.PeriodSquare.zilberPink_of_branches
#check ZilberPink.Legendre.PeriodSquare.finite_simultaneous_of_branches
#print axioms ZilberPink.Legendre.PeriodSquare.finite_simultaneous_of_branches
#check ZilberPink.Legendre.CuspBranches.Admissible.controlled
#print axioms ZilberPink.Legendre.CuspBranches.Admissible.controlled
#check ZilberPink.Legendre.CuspBranches.principal_gap
#print axioms ZilberPink.Legendre.CuspBranches.principal_gap
#check ZilberPink.Legendre.PeriodSquare.zilberPink_of_monic
#print axioms ZilberPink.Legendre.PeriodSquare.zilberPink_of_monic
#check ZilberPink.Legendre.PeriodSquare.zilberPink_of_lowerWeight
#print axioms ZilberPink.Legendre.PeriodSquare.zilberPink_of_lowerWeight
#print ZilberPink.Coordinates.OneArithmeticMatch
#print ZilberPink.Coordinates.ComplexLineMatches
#print ZilberPink.Coordinates.VaryingArithmeticMatches
#print ZilberPink.Coordinates.ConnectedFactoredZilberPink
#print ZilberPink.Coordinates.ConnectedEmbeddedPoints
#print ZilberPink.Coordinates.ConnectedAffinePointBound
#print ZilberPink.Coordinates.DominantMap.DiagonalBound
#check ZilberPink.Coordinates.analyticZilberPink_iff_rationalPoints_of_oneMatch
#print axioms ZilberPink.Coordinates.analyticZilberPink_iff_rationalPoints_of_oneMatch
#check ZilberPink.Coordinates.complexAffineMatches_iff_one
#print axioms ZilberPink.Coordinates.complexAffineMatches_iff_one
#check ZilberPink.Coordinates.complexAffineMatches_iff_line
#print axioms ZilberPink.Coordinates.complexAffineMatches_iff_line
#check ZilberPink.Coordinates.complexAffineMatches_iff_varying
#print axioms ZilberPink.Coordinates.complexAffineMatches_iff_varying
#check ZilberPink.Coordinates.ComplexAffineRealizations.varying
#print axioms ZilberPink.Coordinates.ComplexAffineRealizations.varying
#check ZilberPink.Coordinates.analyticZilberPink_iff_connectedEmbeddedPoints
#print axioms ZilberPink.Coordinates.analyticZilberPink_iff_connectedEmbeddedPoints
#check ZilberPink.Coordinates.analyticZilberPink_iff_connectedFactored
#print axioms ZilberPink.Coordinates.analyticZilberPink_iff_connectedFactored
#check ZilberPink.Coordinates.connectedFactoredZilberPink_iff_degree
#print axioms ZilberPink.Coordinates.connectedFactoredZilberPink_iff_degree
#check ZilberPink.Coordinates.ConnectedEmbeddedPoints.arbitrary
#print axioms ZilberPink.Coordinates.ConnectedEmbeddedPoints.arbitrary
#check ZilberPink.Coordinates.ArithmeticBase.exists_iso
#print axioms ZilberPink.Coordinates.ArithmeticBase.exists_iso
#check ZilberPink.Coordinates.DominantMap.countable_of_diagonal
#print axioms ZilberPink.Coordinates.DominantMap.countable_of_diagonal
#check ZilberPink.Coordinates.DominantMap.defined_graph
#print axioms ZilberPink.Coordinates.DominantMap.defined_graph
#check ZilberPink.Coordinates.ScalarChart.closed_input
#print axioms ZilberPink.Coordinates.ScalarChart.closed_input
#check ZilberPink.Coordinates.ScalarChart.exists_identity_factor
#print axioms ZilberPink.Coordinates.ScalarChart.exists_identity_factor
#check ZilberPink.Coordinates.ScalarChart.embedded
#print axioms ZilberPink.Coordinates.ScalarChart.embedded
#check ZilberPink.Coordinates.ProjectiveModel.StableOverAlgebraics.thin_image_equation
#print axioms ZilberPink.Coordinates.ProjectiveModel.StableOverAlgebraics.thin_image_equation
#check ZilberPink.Coordinates.PrescribedCurve.Mark.visible_iff
#print axioms ZilberPink.Coordinates.PrescribedCurve.Mark.visible_iff
#check ZilberPink.Coordinates.HodgeMinors.flag_of_power
#print axioms ZilberPink.Coordinates.HodgeMinors.flag_of_power
#check ZilberPink.Coordinates.WeightedVariation.nonmeagre_matches_iff_correspondence
#print axioms ZilberPink.Coordinates.WeightedVariation.nonmeagre_matches_iff_correspondence
#check ZilberPink.Coordinates.WeightedVariation.openOrbitBound_of_matches
#print axioms ZilberPink.Coordinates.WeightedVariation.openOrbitBound_of_matches
#check ZilberPink.Coordinates.WeightedVariation.finite_fullMatchSets
#print axioms ZilberPink.Coordinates.WeightedVariation.finite_fullMatchSets
#check ZilberPink.Coordinates.WeightedVariation.nonmeagre_arithmeticFullMatches_iff_fixed
#print axioms ZilberPink.Coordinates.WeightedVariation.nonmeagre_arithmeticFullMatches_iff_fixed
#check ZilberPink.Coordinates.WeightedVariation.arithmeticFullMatches_of_loopRealization
#print axioms ZilberPink.Coordinates.WeightedVariation.arithmeticFullMatches_of_loopRealization
#check ZilberPink.Coordinates.WeightedVariation.exists_moving_comparison
#print axioms ZilberPink.Coordinates.WeightedVariation.exists_moving_comparison
#check ZilberPink.Coordinates.WeightedVariation.exists_joint_match_test
#print axioms ZilberPink.Coordinates.WeightedVariation.exists_joint_match_test
#check ZilberPink.Coordinates.ProjectiveModel.CoverProjection.ParallelField.uniform_on_closed
#print axioms ZilberPink.Coordinates.ProjectiveModel.CoverProjection.ParallelField.uniform_on_closed
#check ZilberPink.Coordinates.ProjectiveModel.CoverProjection.ParallelField.uniform_isolatedDisk
#print axioms ZilberPink.Coordinates.ProjectiveModel.CoverProjection.ParallelField.uniform_isolatedDisk
#check ZilberPink.Coordinates.ProjectiveModel.CoverProjection.ParallelField.uniform_sliceDisk
#print axioms ZilberPink.Coordinates.ProjectiveModel.CoverProjection.ParallelField.uniform_sliceDisk
#check ZilberPink.Legendre.ExtraPuncture.no_dominant
#print axioms ZilberPink.Legendre.ExtraPuncture.no_dominant
#check ZilberPink.Legendre.transcendental_attained
#print axioms ZilberPink.Legendre.transcendental_attained
#check ZilberPink.Legendre.Factors.pointEllipticFinite_iff_line
#print axioms ZilberPink.Legendre.Factors.pointEllipticFinite_iff_line
#check ZilberPink.Legendre.NeatMarker.translates_degree
#print axioms ZilberPink.Legendre.NeatMarker.translates_degree
#check ZilberPink.Legendre.NeatMarker.injective
#print axioms ZilberPink.Legendre.NeatMarker.injective
#check ZilberPink.Legendre.NeatMarker.inverse
#print axioms ZilberPink.Legendre.NeatMarker.inverse
#check ZilberPink.Legendre.NeatMarker.proper_J
#print axioms ZilberPink.Legendre.NeatMarker.proper_J
#check ZilberPink.Legendre.IsogenyHeight.matchIndex_le_degree
#print axioms ZilberPink.Legendre.IsogenyHeight.matchIndex_le_degree
#check ZilberPink.Legendre.IsogenyHeight.ArithmeticParameters.moving_match_bound
#print axioms ZilberPink.Legendre.IsogenyHeight.ArithmeticParameters.moving_match_bound
#check ZilberPink.Legendre.IsogenyHeight.Presentation.height_of_frozen
#print axioms ZilberPink.Legendre.IsogenyHeight.Presentation.height_of_frozen
#check ZilberPink.Legendre.IsogenyHeight.standard_power_special_height
#print axioms ZilberPink.Legendre.IsogenyHeight.standard_power_special_height
#check ZilberPink.Legendre.IsogenyHeight.square_power_special_height
#print axioms ZilberPink.Legendre.IsogenyHeight.square_power_special_height
#check ZilberPink.Legendre.IsogenyHeight.Presentation.optimalHeightBound_of_defect_le_one
#print axioms ZilberPink.Legendre.IsogenyHeight.Presentation.optimalHeightBound_of_defect_le_one
#check ZilberPink.Legendre.IsogenyHeight.regularParametersFinite_of_frozen
#print axioms ZilberPink.Legendre.IsogenyHeight.regularParametersFinite_of_frozen
#check ZilberPink.Legendre.Parameter.principal_four_of_roots
#print axioms ZilberPink.Legendre.Parameter.principal_four_of_roots
#check ZilberPink.Legendre.Parameter.principal_four
#print axioms ZilberPink.Legendre.Parameter.principal_four
#check ZilberPink.Coordinates.Variation.principal_of_frames
#print axioms ZilberPink.Coordinates.Variation.principal_of_frames
#check ZilberPink.Legendre.NeatMarker.axes_of_three
#print axioms ZilberPink.Legendre.NeatMarker.axes_of_three
#check ZilberPink.Legendre.NeatMarker.FreeAxis.mem
#print axioms ZilberPink.Legendre.NeatMarker.FreeAxis.mem
#check ZilberPink.Legendre.NeatMarker.FreeAxis.real_right
#print axioms ZilberPink.Legendre.NeatMarker.FreeAxis.real_right
#check ZilberPink.Legendre.NeatMarker.exists_offsets
#print axioms ZilberPink.Legendre.NeatMarker.exists_offsets
#check ZilberPink.Legendre.NeatMarker.monodromy_le
#print axioms ZilberPink.Legendre.NeatMarker.monodromy_le
#check ZilberPink.Coordinates.analyticZilberPink_iff_connectedLevel
#print axioms ZilberPink.Coordinates.analyticZilberPink_iff_connectedLevel
#check ZilberPink.Coordinates.analyticZilberPink_iff_connectedWeightOne
#print axioms ZilberPink.Coordinates.analyticZilberPink_iff_connectedWeightOne
#check ZilberPink.Coordinates.analyticZilberPink_iff_connectedAffinePoints
#print axioms ZilberPink.Coordinates.analyticZilberPink_iff_connectedAffinePoints
#check ZilberPink.Coordinates.Variation.arithmeticLevel_iff_commensurable
#print axioms ZilberPink.Coordinates.Variation.arithmeticLevel_iff_commensurable
#check ZilberPink.Coordinates.Variation.exists_finite_open_connectedLevel
#print axioms ZilberPink.Coordinates.Variation.exists_finite_open_connectedLevel
#check ZilberPink.Coordinates.RationalGroup.integralIdentityPoints_index
#print axioms ZilberPink.Coordinates.RationalGroup.integralIdentityPoints_index
#check ZilberPink.Coordinates.neatLevel_of_principal
#print axioms ZilberPink.Coordinates.neatLevel_of_principal
#check ZilberPink.Coordinates.NeatLevel.eq_one
#print axioms ZilberPink.Coordinates.NeatLevel.eq_one
#check ZilberPink.Coordinates.AffinePrincipal.pointBound_iff_cover_polynomial
#print axioms ZilberPink.Coordinates.AffinePrincipal.pointBound_iff_cover_polynomial
#print ZilberPink.Coordinates.EmbeddedSystem
#print ZilberPink.Coordinates.EmbeddedSystem.RationalBase
#print ZilberPink.Coordinates.EmbeddedSystem.maximalPoints
#print ZilberPink.Coordinates.EmbeddedSystem.optimalPoints
#print ZilberPink.Coordinates.Variation.maximalDropsIn
#print ZilberPink.Coordinates.Variation.RelativePointTest
#print ZilberPink.Coordinates.MaximalPointTest
#print ZilberPink.Coordinates.MaximalPointNonDensity
#print ZilberPink.Coordinates.RationalPointTest
#print ZilberPink.Coordinates.WeightedVariation.OrbitMatch
#print ZilberPink.Coordinates.ComplexAffineMatches
#print ZilberPink.Coordinates.GenericLevelZilberPink
#print ZilberPink.Coordinates.NeatIntegralZilberPink
#print ZilberPink.Coordinates.PrincipalWeightOneZilberPink
#print ZilberPink.Coordinates.NeatLevel
#check ZilberPink.Coordinates.analyticZilberPink_iff_maximalPoints
#print axioms ZilberPink.Coordinates.analyticZilberPink_iff_maximalPoints
#check ZilberPink.Coordinates.analyticZilberPink_iff_maximalPointNonDensity
#print axioms ZilberPink.Coordinates.analyticZilberPink_iff_maximalPointNonDensity
#check ZilberPink.Coordinates.analyticZilberPink_iff_maximalPointHeight
#print axioms ZilberPink.Coordinates.analyticZilberPink_iff_maximalPointHeight
#check ZilberPink.Coordinates.not_analyticZilberPink_iff_dense_maximalPoints
#print axioms ZilberPink.Coordinates.not_analyticZilberPink_iff_dense_maximalPoints
#check ZilberPink.Coordinates.Variation.finiteOptima_iff_relativePoints
#print axioms ZilberPink.Coordinates.Variation.finiteOptima_iff_relativePoints
#check ZilberPink.Coordinates.Variation.finiteOptima_iff_relativeHeight
#print axioms ZilberPink.Coordinates.Variation.finiteOptima_iff_relativeHeight
#check ZilberPink.Coordinates.Variation.finiteOptima_iff_finite_relativePoints
#print axioms ZilberPink.Coordinates.Variation.finiteOptima_iff_finite_relativePoints
#check ZilberPink.Coordinates.Variation.maximalDrops_generic_image
#print axioms ZilberPink.Coordinates.Variation.maximalDrops_generic_image
#check ZilberPink.Coordinates.Variation.open_maximalPointDrops
#print axioms ZilberPink.Coordinates.Variation.open_maximalPointDrops
#check ZilberPink.Coordinates.EmbeddedSystem.maximalPoints_eq
#print axioms ZilberPink.Coordinates.EmbeddedSystem.maximalPoints_eq
#check ZilberPink.Coordinates.EmbeddedSystem.finite_below
#print axioms ZilberPink.Coordinates.EmbeddedSystem.finite_below
#check ZilberPink.Coordinates.EmbeddedSystem.dense_above
#print axioms ZilberPink.Coordinates.EmbeddedSystem.dense_above
#check ZilberPink.Coordinates.SmallerOrbitTests.step
#print axioms ZilberPink.Coordinates.SmallerOrbitTests.step
#check ZilberPink.Coordinates.EmbeddedSystem.finite_iff_bounded
#print axioms ZilberPink.Coordinates.EmbeddedSystem.finite_iff_bounded
#check ZilberPink.Coordinates.EmbeddedSystem.finite_optimal_iff_height
#print axioms ZilberPink.Coordinates.EmbeddedSystem.finite_optimal_iff_height
#check ZilberPink.Coordinates.rationalWholeTest_iff_points
#print axioms ZilberPink.Coordinates.rationalWholeTest_iff_points
#check ZilberPink.Coordinates.rationalWholeTest_iff_pointHeight
#print axioms ZilberPink.Coordinates.rationalWholeTest_iff_pointHeight
#check ZilberPink.Coordinates.analyticZilberPink_iff_rationalPoints
#print axioms ZilberPink.Coordinates.analyticZilberPink_iff_rationalPoints
#check ZilberPink.Coordinates.exists_embedded_transcendental
#print axioms ZilberPink.Coordinates.exists_embedded_transcendental
#check ZilberPink.Coordinates.exists_nonarithmetic_optimal_point
#print axioms ZilberPink.Coordinates.exists_nonarithmetic_optimal_point
#check ZilberPink.Coordinates.AffinePrincipal.exists_amplification
#print axioms ZilberPink.Coordinates.AffinePrincipal.exists_amplification
#check ZilberPink.Coordinates.ComplexAffineRealizations.matches
#print axioms ZilberPink.Coordinates.ComplexAffineRealizations.matches
#check ZilberPink.Coordinates.analyticZilberPink_iff_rational_of_matches
#print axioms ZilberPink.Coordinates.analyticZilberPink_iff_rational_of_matches
#check ZilberPink.Coordinates.analyticZilberPink_iff_rationalPoints_of_matches
#print axioms ZilberPink.Coordinates.analyticZilberPink_iff_rationalPoints_of_matches
#check ZilberPink.Coordinates.maximalPointTest_iff_rationalPoints_of_matches
#print axioms ZilberPink.Coordinates.maximalPointTest_iff_rationalPoints_of_matches
#check ZilberPink.Coordinates.analyticZilberPink_of_rationalPointHeight
#print axioms ZilberPink.Coordinates.analyticZilberPink_of_rationalPointHeight
#check ZilberPink.Coordinates.WeightedVariation.finiteOptima_of_countable_matches
#print axioms ZilberPink.Coordinates.WeightedVariation.finiteOptima_of_countable_matches
#check ZilberPink.Coordinates.AffinePrincipal.Incidence.exists_recording
#print axioms ZilberPink.Coordinates.AffinePrincipal.Incidence.exists_recording
#check ZilberPink.Coordinates.AffinePrincipal.Incidence.Amplifier.movement
#print axioms ZilberPink.Coordinates.AffinePrincipal.Incidence.Amplifier.movement
#check ZilberPink.Coordinates.AffinePrincipal.Incidence.lift_optimal
#print axioms ZilberPink.Coordinates.AffinePrincipal.Incidence.lift_optimal
#check ZilberPink.Coordinates.AffinePrincipal.Incidence.Recording.sample_mem
#print axioms ZilberPink.Coordinates.AffinePrincipal.Incidence.Recording.sample_mem
#check ZilberPink.Coordinates.AffinePrincipal.Incidence.Recording.fixed_maps
#print axioms ZilberPink.Coordinates.AffinePrincipal.Incidence.Recording.fixed_maps
#check ZilberPink.Coordinates.AffinePrincipal.Incidence.Recording.optimal_probe
#print axioms ZilberPink.Coordinates.AffinePrincipal.Incidence.Recording.optimal_probe
#check ZilberPink.Coordinates.AffinePrincipal.Incidence.Recording.optimal_enlarged
#print axioms ZilberPink.Coordinates.AffinePrincipal.Incidence.Recording.optimal_enlarged
#check ZilberPink.Coordinates.AffinePrincipal.Incidence.Recording.finite_visible
#print axioms ZilberPink.Coordinates.AffinePrincipal.Incidence.Recording.finite_visible
#check ZilberPink.Coordinates.AffinePrincipal.Incidence.Recording.not_dense
#print axioms ZilberPink.Coordinates.AffinePrincipal.Incidence.Recording.not_dense
#check ZilberPink.Legendre.Factors.exists_amplification_of_separation
#print axioms ZilberPink.Legendre.Factors.exists_amplification_of_separation
#check ZilberPink.Coordinates.Tensor.uniform_flagSystem_of_basisHeight
#print axioms ZilberPink.Coordinates.Tensor.uniform_flagSystem_of_basisHeight
#check ZilberPink.Coordinates.Variation.AlgebraicPeriodFactor.restrictToImage
#print axioms ZilberPink.Coordinates.Variation.AlgebraicPeriodFactor.restrictToImage
#check ZilberPink.Coordinates.Variation.AlgebraicPeriodFactor.imageAtypical_eq
#print axioms ZilberPink.Coordinates.Variation.AlgebraicPeriodFactor.imageAtypical_eq
#check ZilberPink.Legendre.ModularSquare.arithmetic_level
#print axioms ZilberPink.Legendre.ModularSquare.arithmetic_level
#check ZilberPink.Legendre.ModularSquare.jPlane
#print axioms ZilberPink.Legendre.ModularSquare.jPlane
#check ZilberPink.Legendre.ModularSquare.chart
#print axioms ZilberPink.Legendre.ModularSquare.chart
#check ZilberPink.Legendre.ModularSquare.period
#print axioms ZilberPink.Legendre.ModularSquare.period
#check ZilberPink.Legendre.ModularSquare.singular_iff
#print axioms ZilberPink.Legendre.ModularSquare.singular_iff
#check ZilberPink.Legendre.ModularSquare.factor
#print axioms ZilberPink.Legendre.ModularSquare.factor
#check ZilberPink.Legendre.PeriodSquare.surjective_factor
#print axioms ZilberPink.Legendre.PeriodSquare.surjective_factor
#check ZilberPink.Legendre.PeriodSquare.factor_atypical_empty
#print axioms ZilberPink.Legendre.PeriodSquare.factor_atypical_empty
#check ZilberPink.Legendre.Reciprocal.product_singular_empty
#print axioms ZilberPink.Legendre.Reciprocal.product_singular_empty
#check ZilberPink.Legendre.Reciprocal.product_atypical_eq_pair
#print axioms ZilberPink.Legendre.Reciprocal.product_atypical_eq_pair
#check ZilberPink.Legendre.Reciprocal.surjective_factor
#print axioms ZilberPink.Legendre.Reciprocal.surjective_factor
#check ZilberPink.Legendre.Reciprocal.ring_regular
#print axioms ZilberPink.Legendre.Reciprocal.ring_regular
#check ZilberPink.Legendre.Reciprocal.factor_atypical_eq_pair
#print axioms ZilberPink.Legendre.Reciprocal.factor_atypical_eq_pair
#check ZilberPink.Legendre.ShiftPlane.irregular_iff
#print axioms ZilberPink.Legendre.ShiftPlane.irregular_iff
#check ZilberPink.Legendre.ShiftPlane.singular_eq_nodes
#print axioms ZilberPink.Legendre.ShiftPlane.singular_eq_nodes
#check ZilberPink.Legendre.ShiftPlane.singular_ncard
#print axioms ZilberPink.Legendre.ShiftPlane.singular_ncard
#check ZilberPink.Legendre.ShiftPlane.ncard_singular_parameters
#print axioms ZilberPink.Legendre.ShiftPlane.ncard_singular_parameters
#check ZilberPink.Legendre.ShiftPlane.diagonal_coordinates
#print axioms ZilberPink.Legendre.ShiftPlane.diagonal_coordinates
#check ZilberPink.Legendre.ShiftPlane.offDiagonal_coordinates
#print axioms ZilberPink.Legendre.ShiftPlane.offDiagonal_coordinates
#check ZilberPink.Legendre.ShiftPlane.algebraic_of_singular
#print axioms ZilberPink.Legendre.ShiftPlane.algebraic_of_singular
#check ZilberPink.Legendre.ShiftPlane.surjective_factor
#print axioms ZilberPink.Legendre.ShiftPlane.surjective_factor
#check ZilberPink.Legendre.ShiftPlane.ring_not_regular_iff
#print axioms ZilberPink.Legendre.ShiftPlane.ring_not_regular_iff
#check ZilberPink.Legendre.ShiftPlane.factor_atypical_iff
#print axioms ZilberPink.Legendre.ShiftPlane.factor_atypical_iff
#check ZilberPink.Legendre.ShiftPlane.combined_bound
#print axioms ZilberPink.Legendre.ShiftPlane.combined_bound
#check ZilberPink.Legendre.ShiftPlane.combined_ne_numerical
#print axioms ZilberPink.Legendre.ShiftPlane.combined_ne_numerical
#check ZilberPink.Legendre.CM.Node.elliptic_reduction_iff
#print axioms ZilberPink.Legendre.CM.Node.elliptic_reduction_iff
#check ZilberPink.Legendre.not_periodMatch_offDiagonal
#print axioms ZilberPink.Legendre.not_periodMatch_offDiagonal
#check ZilberPink.Legendre.ShiftPlane.special_at_node_iff
#print axioms ZilberPink.Legendre.ShiftPlane.special_at_node_iff
#check ZilberPink.Legendre.ShiftPlane.factor_atypical_eq
#print axioms ZilberPink.Legendre.ShiftPlane.factor_atypical_eq
#check ZilberPink.Legendre.ShiftPlane.product_atypical_eq
#print axioms ZilberPink.Legendre.ShiftPlane.product_atypical_eq
#check ZilberPink.Legendre.ShiftPlane.product_atypical_ncard
#print axioms ZilberPink.Legendre.ShiftPlane.product_atypical_ncard
#check ZilberPink.Legendre.ShiftPlane.product_atypical_locus
#print axioms ZilberPink.Legendre.ShiftPlane.product_atypical_locus
#check ZilberPink.Legendre.CM.Node.ratio_eq
#print axioms ZilberPink.Legendre.CM.Node.ratio_eq
#check ZilberPink.Legendre.CM.Node.eisen_coefficient
#print axioms ZilberPink.Legendre.CM.Node.eisen_coefficient
#check ZilberPink.Legendre.CM.Node.exists_norm_unit
#print axioms ZilberPink.Legendre.CM.Node.exists_norm_unit
#check ZilberPink.Legendre.CM.Node.hecke_integral
#print axioms ZilberPink.Legendre.CM.Node.hecke_integral
#check ZilberPink.Legendre.CM.Node.difference_integral
#print axioms ZilberPink.Legendre.CM.Node.difference_integral
#check ZilberPink.Legendre.CM.Node.elliptic_divisibility
#print axioms ZilberPink.Legendre.CM.Node.elliptic_divisibility
#check ZilberPink.Legendre.CM.Node.not_correspondence_offDiagonal
#print axioms ZilberPink.Legendre.CM.Node.not_correspondence_offDiagonal
#check ZilberPink.Coordinates.analyticZilberPink_iff_genericLevel
#print axioms ZilberPink.Coordinates.analyticZilberPink_iff_genericLevel
#check ZilberPink.Coordinates.analyticZilberPink_iff_neatIntegral
#print axioms ZilberPink.Coordinates.analyticZilberPink_iff_neatIntegral
#check ZilberPink.Coordinates.analyticZilberPink_iff_principalWeightOne
#print axioms ZilberPink.Coordinates.analyticZilberPink_iff_principalWeightOne
#check ZilberPink.Coordinates.Variation.neatLevel_principal
#print axioms ZilberPink.Coordinates.Variation.neatLevel_principal
#check ZilberPink.Coordinates.Variation.exists_principal_dominant
#print axioms ZilberPink.Coordinates.Variation.exists_principal_dominant
#print ZilberPink.Coordinates.Variation.AlgebraicPeriodFactor
#print ZilberPink.Coordinates.Variation.algebraicAtypical
#print ZilberPink.Coordinates.AlgebraicPeriodModels
#print ZilberPink.Coordinates.FactoredZilberPink
#print ZilberPink.Coordinates.AlgebraicZilberPink
#print ZilberPink.Coordinates.Variation.GenericPeriodModel
#print ZilberPink.Coordinates.Variation.PeriodCode
#print ZilberPink.Legendre.CM.heckeValues
#print ZilberPink.Legendre.CM.Correspondence
#print ZilberPink.Coordinates.EmbeddedPointBound
#print ZilberPink.Coordinates.WeightOnePointBound
#print ZilberPink.Coordinates.StalkEmbeddedPointBound
#print ZilberPink.Coordinates.EmbeddedWeightOneNonDensity
#print ZilberPink.Legendre.IsogenyHeight.FieldEstimate
#print ZilberPink.Coordinates.EmbeddedRationalTest
#check ZilberPink.Coordinates.AnalyticFunctions.PreservesGerms.iso
#print axioms ZilberPink.Coordinates.AnalyticFunctions.PreservesGerms.iso
#check ZilberPink.Coordinates.algebraicZilberPink_iff_analytic
#print axioms ZilberPink.Coordinates.algebraicZilberPink_iff_analytic
#check ZilberPink.Coordinates.algebraicZilberPink_iff_degree
#print axioms ZilberPink.Coordinates.algebraicZilberPink_iff_degree
#check ZilberPink.Coordinates.factoredZilberPink_small_or_full
#print axioms ZilberPink.Coordinates.factoredZilberPink_small_or_full
#check ZilberPink.Coordinates.ProjectiveModel.generic_quotient
#print axioms ZilberPink.Coordinates.ProjectiveModel.generic_quotient
#check ZilberPink.Coordinates.SmoothPiece.finite_cover
#print axioms ZilberPink.Coordinates.SmoothPiece.finite_cover
#check ZilberPink.Coordinates.ProjectiveModel.StableOverAlgebraics.point_cost_of_chartCost
#print axioms ZilberPink.Coordinates.ProjectiveModel.StableOverAlgebraics.point_cost_of_chartCost
#check ZilberPink.Coordinates.ProjectiveModel.ScalarEquations.value_cost
#print axioms ZilberPink.Coordinates.ProjectiveModel.ScalarEquations.value_cost
#check ZilberPink.Coordinates.Tensor.uniform_basisHeight_of_grade_span
#print axioms ZilberPink.Coordinates.Tensor.uniform_basisHeight_of_grade_span
#check ZilberPink.Coordinates.ModelObj.slot_pointBudget
#print axioms ZilberPink.Coordinates.ModelObj.slot_pointBudget
#check ZilberPink.Coordinates.Variation.AlgebraicPeriodFactor.closure_eq
#print axioms ZilberPink.Coordinates.Variation.AlgebraicPeriodFactor.closure_eq
#check ZilberPink.Coordinates.Variation.AlgebraicPeriodFactor.regular_image
#print axioms ZilberPink.Coordinates.Variation.AlgebraicPeriodFactor.regular_image
#check ZilberPink.Coordinates.Variation.AlgebraicPeriodFactor.regular_iff
#print axioms ZilberPink.Coordinates.Variation.AlgebraicPeriodFactor.regular_iff
#check ZilberPink.Coordinates.Variation.AlgebraicPeriodFactor.period_dimension
#print axioms ZilberPink.Coordinates.Variation.AlgebraicPeriodFactor.period_dimension
#check ZilberPink.Coordinates.Variation.AlgebraicPeriodFactor.defect_eq
#print axioms ZilberPink.Coordinates.Variation.AlgebraicPeriodFactor.defect_eq
#check ZilberPink.Coordinates.Variation.AlgebraicPeriodFactor.singular_iff
#print axioms ZilberPink.Coordinates.Variation.AlgebraicPeriodFactor.singular_iff
#check ZilberPink.Coordinates.Variation.AlgebraicPeriodFactor.image_singular_iff
#print axioms ZilberPink.Coordinates.Variation.AlgebraicPeriodFactor.image_singular_iff
#check ZilberPink.Coordinates.Variation.AlgebraicPeriodFactor.atypical_eq
#print axioms ZilberPink.Coordinates.Variation.AlgebraicPeriodFactor.atypical_eq
#check ZilberPink.Coordinates.Variation.AlgebraicPeriodFactor.homeomorph
#print axioms ZilberPink.Coordinates.Variation.AlgebraicPeriodFactor.homeomorph
#check ZilberPink.Coordinates.Variation.AlgebraicPeriodFactor.preserves
#print axioms ZilberPink.Coordinates.Variation.AlgebraicPeriodFactor.preserves
#check ZilberPink.Coordinates.Variation.AlgebraicPeriodFactor.spaceIso
#print axioms ZilberPink.Coordinates.Variation.AlgebraicPeriodFactor.spaceIso
#check ZilberPink.Coordinates.Variation.AlgebraicPeriodFactor.spaceIso_apply
#print axioms ZilberPink.Coordinates.Variation.AlgebraicPeriodFactor.spaceIso_apply
#check ZilberPink.Coordinates.Variation.exists_pointFactor
#print axioms ZilberPink.Coordinates.Variation.exists_pointFactor
#check ZilberPink.Coordinates.Variation.exists_genericPeriodModel
#print axioms ZilberPink.Coordinates.Variation.exists_genericPeriodModel
#check ZilberPink.Coordinates.Variation.GenericPeriodModel.dimension
#print axioms ZilberPink.Coordinates.Variation.GenericPeriodModel.dimension
#check ZilberPink.Coordinates.Variation.GenericPeriodModel.target_dim
#print axioms ZilberPink.Coordinates.Variation.GenericPeriodModel.target_dim
#check ZilberPink.Coordinates.Variation.GenericPeriodModel.contains_open
#print axioms ZilberPink.Coordinates.Variation.GenericPeriodModel.contains_open
#check ZilberPink.Coordinates.Variation.period_dimension_of_classes
#print axioms ZilberPink.Coordinates.Variation.period_dimension_of_classes
#check ZilberPink.Coordinates.Variation.exists_periodCode
#print axioms ZilberPink.Coordinates.Variation.exists_periodCode
#check ZilberPink.Coordinates.Variation.PeriodCode.finite_cover
#print axioms ZilberPink.Coordinates.Variation.PeriodCode.finite_cover
#check ZilberPink.Coordinates.Variation.PeriodCode.greatest
#print axioms ZilberPink.Coordinates.Variation.PeriodCode.greatest
#check ZilberPink.Coordinates.Variation.PeriodCode.defect_eq
#print axioms ZilberPink.Coordinates.Variation.PeriodCode.defect_eq
#check ZilberPink.Coordinates.Variation.PeriodCode.atypical_eq
#print axioms ZilberPink.Coordinates.Variation.PeriodCode.atypical_eq
#check ZilberPink.Coordinates.Variation.PeriodCode.exists_test
#print axioms ZilberPink.Coordinates.Variation.PeriodCode.exists_test
#check ZilberPink.Coordinates.Variation.near_periodMap_of_full_plot
#print axioms ZilberPink.Coordinates.Variation.near_periodMap_of_full_plot
#check ZilberPink.Coordinates.Variation.dense_represented
#print axioms ZilberPink.Coordinates.Variation.dense_represented
#check ZilberPink.Coordinates.Variation.open_represented
#print axioms ZilberPink.Coordinates.Variation.open_represented
#check ZilberPink.Coordinates.Variation.period_lt_of_missed
#print axioms ZilberPink.Coordinates.Variation.period_lt_of_missed
#check ZilberPink.Coordinates.Variation.missed_period_cover
#print axioms ZilberPink.Coordinates.Variation.missed_period_cover
#check ZilberPink.AffineTest.Test.samples
#print axioms ZilberPink.AffineTest.Test.samples
#check ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.uniform_nearby_disks
#print axioms ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.uniform_nearby_disks
#check ZilberPink.Coordinates.ProjectiveModel.StableOverAlgebraics.exists_coverProjection_in_chart
#print axioms ZilberPink.Coordinates.ProjectiveModel.StableOverAlgebraics.exists_coverProjection_in_chart
#check ZilberPink.Precision.Locus.MaximalSystem.cut_returns
#print axioms ZilberPink.Precision.Locus.MaximalSystem.cut_returns
#check ZilberPink.Precision.Locus.MaximalSystem.cut_returns_nearby
#print axioms ZilberPink.Precision.Locus.MaximalSystem.cut_returns_nearby
#check ZilberPink.Legendre.parameterCost_eq
#print axioms ZilberPink.Legendre.parameterCost_eq
#check ZilberPink.Legendre.discriminant_parameterCost
#print axioms ZilberPink.Legendre.discriminant_parameterCost
#check ZilberPink.Legendre.discriminant_exceptionalCost
#print axioms ZilberPink.Legendre.discriminant_exceptionalCost
#check ZilberPink.Legendre.discriminant_chartCost
#print axioms ZilberPink.Legendre.discriminant_chartCost
#check ZilberPink.Legendre.Parameter.discriminantBound_of_graph
#print axioms ZilberPink.Legendre.Parameter.discriminantBound_of_graph
#check ZilberPink.Legendre.Parameter.intrinsicHeight_discriminant
#print axioms ZilberPink.Legendre.Parameter.intrinsicHeight_discriminant
#check ZilberPink.Legendre.usual_point_height
#print axioms ZilberPink.Legendre.usual_point_height
#check ZilberPink.Legendre.CM.mem_span_smallIntegral
#print axioms ZilberPink.Legendre.CM.mem_span_smallIntegral
#check ZilberPink.Legendre.CM.intrinsicHeight_of_grade
#print axioms ZilberPink.Legendre.CM.intrinsicHeight_of_grade
#check ZilberPink.Legendre.Factors.system_point_height
#print axioms ZilberPink.Legendre.Factors.system_point_height
#check ZilberPink.Legendre.Factors.standard_power_height
#print axioms ZilberPink.Legendre.Factors.standard_power_height
#check ZilberPink.Legendre.PeriodSquare.power_point_height
#print axioms ZilberPink.Legendre.PeriodSquare.power_point_height
#check ZilberPink.Legendre.PeriodSquare.optimalHeightBound
#print axioms ZilberPink.Legendre.PeriodSquare.optimalHeightBound
#check ZilberPink.Legendre.Delta.norm_nome_index
#print axioms ZilberPink.Legendre.Delta.norm_nome_index
#check ZilberPink.Legendre.CM.eq_principal_of_close
#print axioms ZilberPink.Legendre.CM.eq_principal_of_close
#check ZilberPink.Legendre.CM.opposite_periods
#print axioms ZilberPink.Legendre.CM.opposite_periods
#check ZilberPink.Legendre.CM.opposite_principal_false
#print axioms ZilberPink.Legendre.CM.opposite_principal_false
#check ZilberPink.Legendre.neg_not_exceptional
#print axioms ZilberPink.Legendre.neg_not_exceptional
#check ZilberPink.Legendre.shifted_not_exceptional
#print axioms ZilberPink.Legendre.shifted_not_exceptional
#check ZilberPink.Legendre.simultaneousQuadratic_empty
#print axioms ZilberPink.Legendre.simultaneousQuadratic_empty
#check ZilberPink.Legendre.pair_numerical_empty
#print axioms ZilberPink.Legendre.pair_numerical_empty
#check ZilberPink.Legendre.pair_numerical_locus_empty
#print axioms ZilberPink.Legendre.pair_numerical_locus_empty
#check ZilberPink.Legendre.PeriodSquare.AffineGraph.empty_minus_one
#print axioms ZilberPink.Legendre.PeriodSquare.AffineGraph.empty_minus_one
#check ZilberPink.Legendre.CM.PairedLaurent.modular_value
#print axioms ZilberPink.Legendre.CM.PairedLaurent.modular_value
#check ZilberPink.Legendre.CM.map_heckeProduct
#print axioms ZilberPink.Legendre.CM.map_heckeProduct
#check ZilberPink.Legendre.CM.map_heckeValues
#print axioms ZilberPink.Legendre.CM.map_heckeValues
#check ZilberPink.Legendre.CM.correspondence_map_iff
#print axioms ZilberPink.Legendre.CM.correspondence_map_iff
#check ZilberPink.Legendre.CM.correspondence_iff_frac
#print axioms ZilberPink.Legendre.CM.correspondence_iff_frac
#check ZilberPink.Legendre.CM.correspondence_iff_periods
#print axioms ZilberPink.Legendre.CM.correspondence_iff_periods
#check ZilberPink.Legendre.CM.matches_map_iff
#print axioms ZilberPink.Legendre.CM.matches_map_iff
#check ZilberPink.Legendre.CM.returns_iff
#print axioms ZilberPink.Legendre.CM.returns_iff
#check ZilberPink.Legendre.CM.returns_succ_iff
#print axioms ZilberPink.Legendre.CM.returns_succ_iff
#check ZilberPink.Legendre.CM.principal_conjugate_eq
#print axioms ZilberPink.Legendre.CM.principal_conjugate_eq
#check ZilberPink.Legendre.Delta.conjugate_primitive_iff
#print axioms ZilberPink.Legendre.Delta.conjugate_primitive_iff
#check ZilberPink.Legendre.Delta.primitivePoints_map_iff
#print axioms ZilberPink.Legendre.Delta.primitivePoints_map_iff
#check ZilberPink.Legendre.discIndex_eq_iff_conjugate_jInvariant
#print axioms ZilberPink.Legendre.discIndex_eq_iff_conjugate_jInvariant
#check ZilberPink.Legendre.discIndex_stable
#print axioms ZilberPink.Legendre.discIndex_stable
#check ZilberPink.Legendre.discIndex_of_period
#print axioms ZilberPink.Legendre.discIndex_of_period
#check ZilberPink.Legendre.mem_parameterPoints_iff
#print axioms ZilberPink.Legendre.mem_parameterPoints_iff
#check ZilberPink.Legendre.parameterPoints_stable
#print axioms ZilberPink.Legendre.parameterPoints_stable
#check ZilberPink.Legendre.primitivePoints_of_jInvariant
#print axioms ZilberPink.Legendre.primitivePoints_of_jInvariant
#check ZilberPink.Legendre.exists_conjugate_value
#print axioms ZilberPink.Legendre.exists_conjugate_value
#check ZilberPink.Legendre.conjugates_jInvariant
#print axioms ZilberPink.Legendre.conjugates_jInvariant
#check ZilberPink.Legendre.rootSet_jInvariant
#print axioms ZilberPink.Legendre.rootSet_jInvariant
#check ZilberPink.Legendre.degree_jInvariant
#print axioms ZilberPink.Legendre.degree_jInvariant
#check ZilberPink.Coordinates.analyticZilberPink_iff_embeddedPoints
#print axioms ZilberPink.Coordinates.analyticZilberPink_iff_embeddedPoints
#check ZilberPink.Coordinates.analyticZilberPink_iff_weightOnePoints
#print axioms ZilberPink.Coordinates.analyticZilberPink_iff_weightOnePoints
#check ZilberPink.Coordinates.analyticZilberPink_iff_embedded
#print axioms ZilberPink.Coordinates.analyticZilberPink_iff_embedded
#check ZilberPink.Coordinates.analyticZilberPink_iff_factored
#print axioms ZilberPink.Coordinates.analyticZilberPink_iff_factored
#check ZilberPink.Coordinates.factoredZilberPink_iff_degree
#print axioms ZilberPink.Coordinates.factoredZilberPink_iff_degree
#check ZilberPink.Coordinates.stalkEmbeddedPointBound_iff
#print axioms ZilberPink.Coordinates.stalkEmbeddedPointBound_iff
#check ZilberPink.Coordinates.EmbeddedPointBound.weightOne
#print axioms ZilberPink.Coordinates.EmbeddedPointBound.weightOne
#check ZilberPink.Coordinates.FactoredZilberPink.variation
#print axioms ZilberPink.Coordinates.FactoredZilberPink.variation
#check ZilberPink.Coordinates.EmbeddedWeightOneNonDensity.variation
#print axioms ZilberPink.Coordinates.EmbeddedWeightOneNonDensity.variation
#check ZilberPink.Coordinates.Variation.weightOneLift_representation
#print axioms ZilberPink.Coordinates.Variation.weightOneLift_representation
#check ZilberPink.Coordinates.Variation.exists_weightOne_point_drops
#print axioms ZilberPink.Coordinates.Variation.exists_weightOne_point_drops
#check ZilberPink.Coordinates.Variation.exists_weightOne_increments
#print axioms ZilberPink.Coordinates.Variation.exists_weightOne_increments
#check ZilberPink.Coordinates.Variation.openOrbitBound_iff_pullback
#print axioms ZilberPink.Coordinates.Variation.openOrbitBound_iff_pullback
#check ZilberPink.Coordinates.Variation.AlgebraicPeriodFactor.period_of_identity
#print axioms ZilberPink.Coordinates.Variation.AlgebraicPeriodFactor.period_of_identity
#check ZilberPink.Coordinates.Variation.AlgebraicPeriodFactor.atypical_of_smooth_target
#print axioms ZilberPink.Coordinates.Variation.AlgebraicPeriodFactor.atypical_of_smooth_target
#check ZilberPink.Coordinates.AffinePrincipal.Markers.proper_values
#print axioms ZilberPink.Coordinates.AffinePrincipal.Markers.proper_values
#check ZilberPink.Coordinates.AffinePrincipal.Markers.Reader.factor
#print axioms ZilberPink.Coordinates.AffinePrincipal.Markers.Reader.factor
#check ZilberPink.Coordinates.AffinePrincipal.Markers.exists_identity_factor
#print axioms ZilberPink.Coordinates.AffinePrincipal.Markers.exists_identity_factor
#check ZilberPink.Coordinates.AffinePrincipal.Markers.openPointBound_of_markers
#print axioms ZilberPink.Coordinates.AffinePrincipal.Markers.openPointBound_of_markers
#check ZilberPink.Coordinates.AffinePrincipal.Markers.openPointBound_of_sum
#print axioms ZilberPink.Coordinates.AffinePrincipal.Markers.openPointBound_of_sum
#check ZilberPink.Legendre.Translates.injective
#print axioms ZilberPink.Legendre.Translates.injective
#check ZilberPink.Legendre.Translates.inverse
#print axioms ZilberPink.Legendre.Translates.inverse
#check ZilberPink.Coordinates.ProjectiveModel.StableOverAlgebraics.exists_chart_bandDisks
#print axioms ZilberPink.Coordinates.ProjectiveModel.StableOverAlgebraics.exists_chart_bandDisks
#check ZilberPink.Coordinates.ProjectiveModel.CoverProjection.ParallelField.ChartBudget.nearby
#print axioms ZilberPink.Coordinates.ProjectiveModel.CoverProjection.ParallelField.ChartBudget.nearby
#check ZilberPink.Coordinates.ProjectiveModel.CoverProjection.ParallelField.level_bound
#print axioms ZilberPink.Coordinates.ProjectiveModel.CoverProjection.ParallelField.level_bound
#check ZilberPink.Coordinates.ProjectiveModel.CoverProjection.ParallelField.region_packets
#print axioms ZilberPink.Coordinates.ProjectiveModel.CoverProjection.ParallelField.region_packets
#check ZilberPink.Coordinates.ProjectiveModel.SurjectiveCurve.readsChangedBand
#print axioms ZilberPink.Coordinates.ProjectiveModel.SurjectiveCurve.readsChangedBand
#check ZilberPink.Legendre.IsogenyHeight.matchIndex_le_iff
#print axioms ZilberPink.Legendre.IsogenyHeight.matchIndex_le_iff
#check ZilberPink.Legendre.IsogenyHeight.matchIndex_map
#print axioms ZilberPink.Legendre.IsogenyHeight.matchIndex_map
#check ZilberPink.Legendre.IsogenyHeight.matchIndex_CM
#print axioms ZilberPink.Legendre.IsogenyHeight.matchIndex_CM
#check ZilberPink.Legendre.IsogenyHeight.Presentation.height_bounded_matches
#print axioms ZilberPink.Legendre.IsogenyHeight.Presentation.height_bounded_matches
#check ZilberPink.Legendre.IsogenyHeight.determinantBound_iff_fieldEstimate
#print axioms ZilberPink.Legendre.IsogenyHeight.determinantBound_iff_fieldEstimate
#check ZilberPink.Legendre.IsogenyHeight.determinantBound_iff_square_drop
#print axioms ZilberPink.Legendre.IsogenyHeight.determinantBound_iff_square_drop
#check ZilberPink.Legendre.IsogenyHeight.determinantBound_iff_cube_drop
#print axioms ZilberPink.Legendre.IsogenyHeight.determinantBound_iff_cube_drop
#check ZilberPink.Legendre.IsogenyHeight.determinantBound_iff_powers
#print axioms ZilberPink.Legendre.IsogenyHeight.determinantBound_iff_powers
#check ZilberPink.Legendre.IsogenyHeight.DeterminantBits.regularParametersFinite
#print axioms ZilberPink.Legendre.IsogenyHeight.DeterminantBits.regularParametersFinite
#check ZilberPink.Coordinates.UpperCharts.hodgeDomain_eq_univ
#print axioms ZilberPink.Coordinates.UpperCharts.hodgeDomain_eq_univ
#check ZilberPink.Legendre.Modular.mem_level_iff
#print axioms ZilberPink.Legendre.Modular.mem_level_iff
#check ZilberPink.Legendre.Modular.jLine
#print axioms ZilberPink.Legendre.Modular.jLine
#check ZilberPink.Legendre.Modular.analytic_extensions
#print axioms ZilberPink.Legendre.Modular.analytic_extensions
#check ZilberPink.Legendre.Parameter.jFactor
#print axioms ZilberPink.Legendre.Parameter.jFactor
#check ZilberPink.Legendre.usual_arithmetic_level
#print axioms ZilberPink.Legendre.usual_arithmetic_level
#check ZilberPink.Legendre.usualFactor
#print axioms ZilberPink.Legendre.usualFactor
#check ZilberPink.Legendre.usualPeriodIso
#print axioms ZilberPink.Legendre.usualPeriodIso
#check ZilberPink.Legendre.surjective_usualFactor
#print axioms ZilberPink.Legendre.surjective_usualFactor
#check ZilberPink.Legendre.usualFactor_empty
#print axioms ZilberPink.Legendre.usualFactor_empty
#check ZilberPink.Legendre.usualFactor_finite
#print axioms ZilberPink.Legendre.usualFactor_finite
#check ZilberPink.Coordinates.WeightedVariation.MarkedProjection.of_mem
#print axioms ZilberPink.Coordinates.WeightedVariation.MarkedProjection.of_mem
#check ZilberPink.Coordinates.WeightedVariation.MarkedProjection.maps_generic
#print axioms ZilberPink.Coordinates.WeightedVariation.MarkedProjection.maps_generic
#check ZilberPink.Coordinates.WeightedVariation.MarkedProjection.projected_lift
#print axioms ZilberPink.Coordinates.WeightedVariation.MarkedProjection.projected_lift
#check ZilberPink.Coordinates.WeightedVariation.MarkedProjection.projectable_sup
#print axioms ZilberPink.Coordinates.WeightedVariation.MarkedProjection.projectable_sup
#check ZilberPink.Legendre.Modular.Displays.extension
#print axioms ZilberPink.Legendre.Modular.Displays.extension
#check ZilberPink.Legendre.Parameter.exists_modular_coordinate_of_projection
#print axioms ZilberPink.Legendre.Parameter.exists_modular_coordinate_of_projection
#check ZilberPink.Legendre.Parameter.exists_modular_coordinate
#print axioms ZilberPink.Legendre.Parameter.exists_modular_coordinate
#check ZilberPink.Coordinates.analyticAt_of_comp_open
#print axioms ZilberPink.Coordinates.analyticAt_of_comp_open
#check ZilberPink.Coordinates.HodgeProduct.polarized
#print axioms ZilberPink.Coordinates.HodgeProduct.polarized
#check ZilberPink.Coordinates.HodgeProduct.horizontalFrame
#print axioms ZilberPink.Coordinates.HodgeProduct.horizontalFrame
#check ZilberPink.Coordinates.Variation.tensorProduct
#print axioms ZilberPink.Coordinates.Variation.tensorProduct
#check ZilberPink.Coordinates.Variation.inclusion_change
#print axioms ZilberPink.Coordinates.Variation.inclusion_change
#check ZilberPink.Coordinates.Variation.pairedTensor_subobject
#print axioms ZilberPink.Coordinates.Variation.pairedTensor_subobject
#check ZilberPink.Coordinates.Variation.pairedTensor_pointOrbitRank
#print axioms ZilberPink.Coordinates.Variation.pairedTensor_pointOrbitRank
#check ZilberPink.Coordinates.HodgeProduct.pair_kernel
#print axioms ZilberPink.Coordinates.HodgeProduct.pair_kernel
#check ZilberPink.Coordinates.Variation.pairedTensor_constant_period
#print axioms ZilberPink.Coordinates.Variation.pairedTensor_constant_period
#check ZilberPink.Coordinates.Variation.weightOneRealization_orbit
#print axioms ZilberPink.Coordinates.Variation.weightOneRealization_orbit
#check ZilberPink.Coordinates.Variation.weightOneRealization_period
#print axioms ZilberPink.Coordinates.Variation.weightOneRealization_period
#check ZilberPink.Coordinates.Variation.weightOneRealization_finiteOptima
#print axioms ZilberPink.Coordinates.Variation.weightOneRealization_finiteOptima
#check ZilberPink.Coordinates.Variation.weightOneRealization_special
#print axioms ZilberPink.Coordinates.Variation.weightOneRealization_special
#check ZilberPink.Coordinates.Variation.weightOneRealization_numerical
#print axioms ZilberPink.Coordinates.Variation.weightOneRealization_numerical
#check ZilberPink.Coordinates.Variation.weightOneRealization_defect
#print axioms ZilberPink.Coordinates.Variation.weightOneRealization_defect
#check ZilberPink.Coordinates.AffinePrincipal.Markers.map_cut
#print axioms ZilberPink.Coordinates.AffinePrincipal.Markers.map_cut
#check ZilberPink.Coordinates.EmbeddedRationalTest.onCut
#print axioms ZilberPink.Coordinates.EmbeddedRationalTest.onCut
#check ZilberPink.Coordinates.EmbeddedRationalTest.arithmetic
#print axioms ZilberPink.Coordinates.EmbeddedRationalTest.arithmetic
#check ZilberPink.Coordinates.embeddedRationalTest_iff_rational
#print axioms ZilberPink.Coordinates.embeddedRationalTest_iff_rational
#check ZilberPink.Coordinates.analyticZilberPink_iff_embeddedRational
#print axioms ZilberPink.Coordinates.analyticZilberPink_iff_embeddedRational
#print ZilberPink.Legendre.Delta.J
#print ZilberPink.Legendre.CM.primitivePoints
#print ZilberPink.Legendre.discIndex
#print ZilberPink.Legendre.AtInfinity.CMRoots
#print ZilberPink.Legendre.AtInfinity.NoLines
#check ZilberPink.Legendre.CM.Generator.polynomial
#print axioms ZilberPink.Legendre.CM.Generator.polynomial
#check ZilberPink.Legendre.Delta.integral_J
#print axioms ZilberPink.Legendre.Delta.integral_J
#check ZilberPink.Legendre.Delta.mixed_divisible
#print axioms ZilberPink.Legendre.Delta.mixed_divisible
#check ZilberPink.Legendre.CM.principal_of_prime_steps
#print axioms ZilberPink.Legendre.CM.principal_of_prime_steps
#check ZilberPink.Legendre.Delta.conjugate_principal
#print axioms ZilberPink.Legendre.Delta.conjugate_principal
#check ZilberPink.Legendre.Delta.conjugate_of_primitive
#print axioms ZilberPink.Legendre.Delta.conjugate_of_primitive
#check ZilberPink.Legendre.Delta.principal_large
#print axioms ZilberPink.Legendre.Delta.principal_large
#check ZilberPink.Legendre.Delta.principal_norm_gap
#print axioms ZilberPink.Legendre.Delta.principal_norm_gap
#check ZilberPink.Legendre.finite_discIndex
#print axioms ZilberPink.Legendre.finite_discIndex
#check ZilberPink.Legendre.inverse_j_bound
#print axioms ZilberPink.Legendre.inverse_j_bound
#check ZilberPink.Legendre.finite_of_conjugate_bounds
#print axioms ZilberPink.Legendre.finite_of_conjugate_bounds
#check ZilberPink.Legendre.finite_reciprocal_at
#print axioms ZilberPink.Legendre.finite_reciprocal_at
#check ZilberPink.Legendre.AtInfinity.CMRoots.matching
#print axioms ZilberPink.Legendre.AtInfinity.CMRoots.matching
#check ZilberPink.Legendre.AtInfinity.finite_relations
#print axioms ZilberPink.Legendre.AtInfinity.finite_relations
#check ZilberPink.Legendre.PeriodSquare.finiteOptima_of_j_relations
#print axioms ZilberPink.Legendre.PeriodSquare.finiteOptima_of_j_relations
#check ZilberPink.Legendre.PeriodSquare.zilberPink_of_j_relations
#print axioms ZilberPink.Legendre.PeriodSquare.zilberPink_of_j_relations
#check ZilberPink.Legendre.finite_shifted
#print axioms ZilberPink.Legendre.finite_shifted
#check ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.polynomial_kernel_cover
#print axioms ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.polynomial_kernel_cover
#check ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.curve_coarse_packets
#print axioms ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.curve_coarse_packets
#check ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.curve_dyadic_packets
#print axioms ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.curve_dyadic_packets
#check ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.curve_all_sheets
#print axioms ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.curve_all_sheets
#check ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.curve_translations
#print axioms ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.curve_translations
#check ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.KernelAt.defined_deck
#print axioms ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.KernelAt.defined_deck
#check ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.KernelAt.fiber_inField
#print axioms ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.KernelAt.fiber_inField
#check ZilberPink.SheetReturns.CoordinateCover.exists_regular_part
#print axioms ZilberPink.SheetReturns.CoordinateCover.exists_regular_part
#check ZilberPink.Precision.Locus.MaximalSystem.reachable_component_returns
#print axioms ZilberPink.Precision.Locus.MaximalSystem.reachable_component_returns
#check ZilberPink.Precision.Locus.MaximalSystem.disk_returns_component
#print axioms ZilberPink.Precision.Locus.MaximalSystem.disk_returns_component
#check ZilberPink.Precision.Locus.MaximalSystem.disk_returns_component_small
#print axioms ZilberPink.Precision.Locus.MaximalSystem.disk_returns_component_small
#check ZilberPink.Legendre.Delta.unit_asymptotic
#print axioms ZilberPink.Legendre.Delta.unit_asymptotic
#check ZilberPink.Legendre.Delta.h_tau
#print axioms ZilberPink.Legendre.Delta.h_tau
#check ZilberPink.Legendre.Delta.J_patch
#print axioms ZilberPink.Legendre.Delta.J_patch
#check ZilberPink.Legendre.Modular.homeomorph
#print axioms ZilberPink.Legendre.Modular.homeomorph
#check ZilberPink.Legendre.Delta.J_eq_iff
#print axioms ZilberPink.Legendre.Delta.J_eq_iff
#check ZilberPink.Legendre.Delta.exists_period
#print axioms ZilberPink.Legendre.Delta.exists_period
#check ZilberPink.Legendre.exceptional_iff_singular_modulus
#print axioms ZilberPink.Legendre.exceptional_iff_singular_modulus
#check ZilberPink.Legendre.exceptional_integral_j
#print axioms ZilberPink.Legendre.exceptional_integral_j
#check ZilberPink.Legendre.exceptional_integral_scaled
#print axioms ZilberPink.Legendre.exceptional_integral_scaled
#check ZilberPink.Legendre.rational_exceptional_iff
#print axioms ZilberPink.Legendre.rational_exceptional_iff
#check ZilberPink.Legendre.PeriodSquare.AffineGraph.arithmetic_curve
#print axioms ZilberPink.Legendre.PeriodSquare.AffineGraph.arithmetic_curve
#check ZilberPink.Legendre.PeriodSquare.AffineGraph.translated_third
#print axioms ZilberPink.Legendre.PeriodSquare.AffineGraph.translated_third
#check ZilberPink.Legendre.PeriodSquare.AffineGraph.finite_union
#print axioms ZilberPink.Legendre.PeriodSquare.AffineGraph.finite_union
#check ZilberPink.Legendre.PeriodSquare.AffineGraph.pullbackZilberPink
#print axioms ZilberPink.Legendre.PeriodSquare.AffineGraph.pullbackZilberPink
#check ZilberPink.Legendre.CM.exists_threshold
#print axioms ZilberPink.Legendre.CM.exists_threshold
#check ZilberPink.Legendre.Reciprocal.j_product
#print axioms ZilberPink.Legendre.Reciprocal.j_product
#check ZilberPink.Legendre.Reciprocal.two_simultaneous
#print axioms ZilberPink.Legendre.Reciprocal.two_simultaneous
#check ZilberPink.Legendre.Reciprocal.ranks
#print axioms ZilberPink.Legendre.Reciprocal.ranks
#check ZilberPink.Legendre.Reciprocal.moving_ranks
#print axioms ZilberPink.Legendre.Reciprocal.moving_ranks
#check ZilberPink.Legendre.Reciprocal.not_spread
#print axioms ZilberPink.Legendre.Reciprocal.not_spread
#check ZilberPink.Legendre.Reciprocal.arithmetic_curve
#print axioms ZilberPink.Legendre.Reciprocal.arithmetic_curve
#check ZilberPink.Legendre.Reciprocal.numerical_iff
#print axioms ZilberPink.Legendre.Reciprocal.numerical_iff
#check ZilberPink.Legendre.Reciprocal.two_atypical
#print axioms ZilberPink.Legendre.Reciprocal.two_atypical
#check ZilberPink.Legendre.Reciprocal.finite_combined
#print axioms ZilberPink.Legendre.Reciprocal.finite_combined
#check ZilberPink.Legendre.Reciprocal.pullbackZilberPink
#print axioms ZilberPink.Legendre.Reciprocal.pullbackZilberPink
#check ZilberPink.Legendre.Reciprocal.movingRealization_arithmetic
#print axioms ZilberPink.Legendre.Reciprocal.movingRealization_arithmetic
#check ZilberPink.Legendre.Reciprocal.point_tests
#print axioms ZilberPink.Legendre.Reciprocal.point_tests
#check ZilberPink.Legendre.Reciprocal.moving_tests
#print axioms ZilberPink.Legendre.Reciprocal.moving_tests
#check ZilberPink.Legendre.shifted_partial
#print axioms ZilberPink.Legendre.shifted_partial
#check ZilberPink.Legendre.shifted_bound
#print axioms ZilberPink.Legendre.shifted_bound
#check ZilberPink.Legendre.finite_shifted_equal
#print axioms ZilberPink.Legendre.finite_shifted_equal
#check ZilberPink.Legendre.finite_simultaneousQuadratic
#print axioms ZilberPink.Legendre.finite_simultaneousQuadratic
#check ZilberPink.Legendre.pair_point_tests
#print axioms ZilberPink.Legendre.pair_point_tests
#check ZilberPink.Legendre.pair_moving_tests
#print axioms ZilberPink.Legendre.pair_moving_tests
#check ZilberPink.Legendre.pair_finite_union
#print axioms ZilberPink.Legendre.pair_finite_union
#check ZilberPink.Legendre.pair_pullbackZilberPink
#print axioms ZilberPink.Legendre.pair_pullbackZilberPink
#check ZilberPink.Legendre.PeriodSquare.AffineGraph.finiteOptima_minus_one
#print axioms ZilberPink.Legendre.PeriodSquare.AffineGraph.finiteOptima_minus_one
#check ZilberPink.PrimeChart.local_krullDim
#print axioms ZilberPink.PrimeChart.local_krullDim
#check ZilberPink.PrimeChart.exists_transverse_normalization
#print axioms ZilberPink.PrimeChart.exists_transverse_normalization
#check ZilberPink.PrimeChart.regularAt_iff_regularLocalRing
#print axioms ZilberPink.PrimeChart.regularAt_iff_regularLocalRing
#check ZilberPink.Coordinates.ProjectiveModel.coheight_chartPrime_eq_height
#print axioms ZilberPink.Coordinates.ProjectiveModel.coheight_chartPrime_eq_height
#check ZilberPink.Coordinates.ProjectiveModel.localRing_krullDim
#print axioms ZilberPink.Coordinates.ProjectiveModel.localRing_krullDim
#check ZilberPink.Coordinates.ProjectiveModel.mem_localGerm_range
#print axioms ZilberPink.Coordinates.ProjectiveModel.mem_localGerm_range
#check ZilberPink.Coordinates.ProjectiveModel.localGerm_equiv
#print axioms ZilberPink.Coordinates.ProjectiveModel.localGerm_equiv
#check ZilberPink.Coordinates.ProjectiveModel.regularAt_iff_regularLocalRing
#print axioms ZilberPink.Coordinates.ProjectiveModel.regularAt_iff_regularLocalRing
#check ZilberPink.Coordinates.ProjectiveModel.mem_coordinateSingular_iff_not_regularLocalRing
#print axioms ZilberPink.Coordinates.ProjectiveModel.mem_coordinateSingular_iff_not_regularLocalRing
#check ZilberPink.Coordinates.ProjectiveModel.smooth_iff_regularLocalRing
#print axioms ZilberPink.Coordinates.ProjectiveModel.smooth_iff_regularLocalRing
#check ZilberPink.Coordinates.DomainQuotient.EmbeddingChart.regular_iff_regularLocalRing
#print axioms ZilberPink.Coordinates.DomainQuotient.EmbeddingChart.regular_iff_regularLocalRing
#check ZilberPink.Coordinates.PolarizedQuotient.ModelGerm.regular_iff_regularLocalRing
#print axioms ZilberPink.Coordinates.PolarizedQuotient.ModelGerm.regular_iff_regularLocalRing
#check ZilberPink.Legendre.Delta.J_mul_h
#print axioms ZilberPink.Legendre.Delta.J_mul_h
#check ZilberPink.Legendre.Delta.norm_h_bound
#print axioms ZilberPink.Legendre.Delta.norm_h_bound
#check ZilberPink.Legendre.CM.disk_tau_bound
#print axioms ZilberPink.Legendre.CM.disk_tau_bound
#check ZilberPink.Legendre.CM.Equation.disk_eq
#print axioms ZilberPink.Legendre.CM.Equation.disk_eq
#check ZilberPink.Legendre.CM.disk_separated
#print axioms ZilberPink.Legendre.CM.disk_separated
#check ZilberPink.Legendre.CM.exists_reciprocal_period
#print axioms ZilberPink.Legendre.CM.exists_reciprocal_period
#check ZilberPink.Legendre.CM.reciprocal_principal_zero
#print axioms ZilberPink.Legendre.CM.reciprocal_principal_zero
#check ZilberPink.Legendre.reciprocal_j_zero
#print axioms ZilberPink.Legendre.reciprocal_j_zero
#check ZilberPink.Legendre.reciprocal_exact
#print axioms ZilberPink.Legendre.reciprocal_exact
#check ZilberPink.Legendre.Reciprocal.plus_ne_minus
#print axioms ZilberPink.Legendre.Reciprocal.plus_ne_minus
#check ZilberPink.Legendre.Reciprocal.numerical_eq_pair
#print axioms ZilberPink.Legendre.Reciprocal.numerical_eq_pair
#check ZilberPink.Legendre.Reciprocal.numerical_locus_eq_pair
#print axioms ZilberPink.Legendre.Reciprocal.numerical_locus_eq_pair
#check ZilberPink.Legendre.Reciprocal.curve_inter_simultaneous
#print axioms ZilberPink.Legendre.Reciprocal.curve_inter_simultaneous
#check ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.uniform_returnDisk
#print axioms ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.uniform_returnDisk
#check ZilberPink.Coordinates.ProjectiveModel.StableOverAlgebraics.exists_uniform_bandDisks
#print axioms ZilberPink.Coordinates.ProjectiveModel.StableOverAlgebraics.exists_uniform_bandDisks
#print ZilberPink.Coordinates.Tensor.basisFormats
#print ZilberPink.Coordinates.PointDegreeBound
#print ZilberPink.Coordinates.OptimalPointHeightBound
#print ZilberPink.Coordinates.RationalMovingTest
#check ZilberPink.Coordinates.Tensor.exists_detector_in_basisFormats
#print axioms ZilberPink.Coordinates.Tensor.exists_detector_in_basisFormats
#check ZilberPink.Coordinates.Tensor.LineDetector.exists_stack_dot
#print axioms ZilberPink.Coordinates.Tensor.LineDetector.exists_stack_dot
#check ZilberPink.Coordinates.Tensor.LineDetector.of_pairBound
#print axioms ZilberPink.Coordinates.Tensor.LineDetector.of_pairBound
#check ZilberPink.Coordinates.Variation.intrinsic_detector
#print axioms ZilberPink.Coordinates.Variation.intrinsic_detector
#check ZilberPink.Coordinates.Variation.finite_special_height
#print axioms ZilberPink.Coordinates.Variation.finite_special_height
#check ZilberPink.Coordinates.Variation.finite_optima_height
#print axioms ZilberPink.Coordinates.Variation.finite_optima_height
#check ZilberPink.Coordinates.Variation.finite_optima_iff_height
#print axioms ZilberPink.Coordinates.Variation.finite_optima_iff_height
#check ZilberPink.Coordinates.Variation.closure_pointsBelow_ne_univ
#print axioms ZilberPink.Coordinates.Variation.closure_pointsBelow_ne_univ
#check ZilberPink.Coordinates.Variation.large_point_of_dense
#print axioms ZilberPink.Coordinates.Variation.large_point_of_dense
#check ZilberPink.Coordinates.AffinePrincipal.exists_equationBelow
#print axioms ZilberPink.Coordinates.AffinePrincipal.exists_equationBelow
#check ZilberPink.Coordinates.AffinePrincipal.leastDegree_mono
#print axioms ZilberPink.Coordinates.AffinePrincipal.leastDegree_mono
#check ZilberPink.Coordinates.AffinePrincipal.uniform_degree_iff
#print axioms ZilberPink.Coordinates.AffinePrincipal.uniform_degree_iff
#check ZilberPink.Coordinates.analyticZilberPink_iff_degree
#print axioms ZilberPink.Coordinates.analyticZilberPink_iff_degree
#check ZilberPink.Coordinates.AffineOptimalBound.orbit_lt
#print axioms ZilberPink.Coordinates.AffineOptimalBound.orbit_lt
#check ZilberPink.Coordinates.analyticZilberPink_iff_optimal_point_height
#print axioms ZilberPink.Coordinates.analyticZilberPink_iff_optimal_point_height
#check ZilberPink.SheetReturns.CoordinateCover.overField_of_prime
#print axioms ZilberPink.SheetReturns.CoordinateCover.overField_of_prime
#check ZilberPink.SheetReturns.CoordinateCover.OverField.total_iff
#print axioms ZilberPink.SheetReturns.CoordinateCover.OverField.total_iff
#check ZilberPink.Precision.Locus.MaximalSystem.CoarseBox.returns_overField
#print axioms ZilberPink.Precision.Locus.MaximalSystem.CoarseBox.returns_overField
#check ZilberPink.Precision.Locus.MaximalSystem.disk_returns_overField
#print axioms ZilberPink.Precision.Locus.MaximalSystem.disk_returns_overField
#check ZilberPink.Precision.Locus.MaximalSystem.disk_returns_small
#print axioms ZilberPink.Precision.Locus.MaximalSystem.disk_returns_small
#check ZilberPink.Coordinates.AffinePrincipal.map_rationalPower
#print axioms ZilberPink.Coordinates.AffinePrincipal.map_rationalPower
#check ZilberPink.Coordinates.AffinePrincipal.powerIso_act
#print axioms ZilberPink.Coordinates.AffinePrincipal.powerIso_act
#check ZilberPink.Coordinates.Variation.MonodromySplit.noMonodromyInvariants
#print axioms ZilberPink.Coordinates.Variation.MonodromySplit.noMonodromyInvariants
#check ZilberPink.Coordinates.Variation.FiniteMonodromyOrbit.lie_mulVec
#print axioms ZilberPink.Coordinates.Variation.FiniteMonodromyOrbit.lie_mulVec
#check ZilberPink.Coordinates.Variation.NoMonodromyInvariants.noFixedSubsystem
#print axioms ZilberPink.Coordinates.Variation.NoMonodromyInvariants.noFixedSubsystem
#check ZilberPink.Coordinates.RationalMovingTest.ordinaryPowerFinite
#print axioms ZilberPink.Coordinates.RationalMovingTest.ordinaryPowerFinite
#check ZilberPink.Coordinates.rationalWholeTest_iff_moving
#print axioms ZilberPink.Coordinates.rationalWholeTest_iff_moving
#check ZilberPink.Coordinates.rationalMovingTest_iff_stable
#print axioms ZilberPink.Coordinates.rationalMovingTest_iff_stable
#check ZilberPink.Coordinates.rationalWholeTest_iff_noFixedSubsystem
#print axioms ZilberPink.Coordinates.rationalWholeTest_iff_noFixedSubsystem
#check ZilberPink.Coordinates.Variation.EqualLoopTraces.defect_eq_of_full
#print axioms ZilberPink.Coordinates.Variation.EqualLoopTraces.defect_eq_of_full
#check ZilberPink.Coordinates.ModelObj.finite_defect_representatives
#print axioms ZilberPink.Coordinates.ModelObj.finite_defect_representatives
#check ZilberPink.Coordinates.rationalWholeTest_iff_representatives
#print axioms ZilberPink.Coordinates.rationalWholeTest_iff_representatives
#check ZilberPink.Coordinates.RationalMovingTest.countable_index
#print axioms ZilberPink.Coordinates.RationalMovingTest.countable_index
#check ZilberPink.Coordinates.rationalWholeTest_iff_countable
#print axioms ZilberPink.Coordinates.rationalWholeTest_iff_countable
#print ZilberPink.Coordinates.PointPolynomialTest
#print ZilberPink.Coordinates.AffineSinglePointBound
#print ZilberPink.Coordinates.Variation.OpenPointBound
#print ZilberPink.Coordinates.Variation.FullMonodromyLie
#print ZilberPink.Coordinates.Variation.monodromyDimension
#print ZilberPink.Coordinates.AffineSingleBound
#print ZilberPink.Coordinates.AffineMovingBound
#print ZilberPink.Coordinates.AffineMovingPowers
#print ZilberPink.Coordinates.AffineWholeArithmetic
#print ZilberPink.Coordinates.RationalWholeTest
#print ZilberPink.Coordinates.ComplexAffineRealizations
#print ZilberPink.Coordinates.Variation.PullbackZilberPink
#print ZilberPink.Coordinates.ThreePointOptima
#print ZilberPink.Legendre.PeriodSquare.ArithmeticCurves
#check ZilberPink.Coordinates.analyticZilberPink_iff_polynomial
#print axioms ZilberPink.Coordinates.analyticZilberPink_iff_polynomial
#check ZilberPink.Coordinates.analyticZilberPink_iff_points
#print axioms ZilberPink.Coordinates.analyticZilberPink_iff_points
#check ZilberPink.Coordinates.analyticZilberPink_iff_single
#print axioms ZilberPink.Coordinates.analyticZilberPink_iff_single
#check ZilberPink.Coordinates.analyticZilberPink_iff_affine_powers
#print axioms ZilberPink.Coordinates.analyticZilberPink_iff_affine_powers
#check ZilberPink.Coordinates.analyticZilberPink_iff_affine
#print axioms ZilberPink.Coordinates.analyticZilberPink_iff_affine
#check ZilberPink.Coordinates.rationalWholeTest_iff_stable
#print axioms ZilberPink.Coordinates.rationalWholeTest_iff_stable
#check ZilberPink.Coordinates.analyticZilberPink_iff_rational
#print axioms ZilberPink.Coordinates.analyticZilberPink_iff_rational
#check ZilberPink.Coordinates.analyticZilberPink_of_affine
#print axioms ZilberPink.Coordinates.analyticZilberPink_of_affine
#check ZilberPink.Coordinates.AffineSinglePointBound.orbit_lt
#print axioms ZilberPink.Coordinates.AffineSinglePointBound.orbit_lt
#check ZilberPink.Coordinates.GenericSlice.countable_exceptions
#print axioms ZilberPink.Coordinates.GenericSlice.countable_exceptions
#check ZilberPink.Coordinates.GenericSlice.finite_witness_values
#print axioms ZilberPink.Coordinates.GenericSlice.finite_witness_values
#check ZilberPink.Coordinates.Variation.not_dense_sweptDrops
#print axioms ZilberPink.Coordinates.Variation.not_dense_sweptDrops
#check ZilberPink.Coordinates.Variation.exists_immersive_slice
#print axioms ZilberPink.Coordinates.Variation.exists_immersive_slice
#check ZilberPink.Coordinates.DirectImage.Charts.quotient
#print axioms ZilberPink.Coordinates.DirectImage.Charts.quotient
#check ZilberPink.Coordinates.Variation.defect_drop_product
#print axioms ZilberPink.Coordinates.Variation.defect_drop_product
#check ZilberPink.Coordinates.WeightedVariation.openPointBound_fixed_of_power
#print axioms ZilberPink.Coordinates.WeightedVariation.openPointBound_fixed_of_power
#check ZilberPink.Coordinates.WeightedVariation.openOrbitBound_fixed_of_power
#print axioms ZilberPink.Coordinates.WeightedVariation.openOrbitBound_fixed_of_power
#check ZilberPink.Coordinates.ProjectiveModel.CoverProjection.bound_of_target
#print axioms ZilberPink.Coordinates.ProjectiveModel.CoverProjection.bound_of_target
#check ZilberPink.Coordinates.AffinePrincipal.rational_multiple
#print axioms ZilberPink.Coordinates.AffinePrincipal.rational_multiple
#check ZilberPink.Coordinates.ProjectiveModel.RegularInCharts.finite_whole_of_induced
#print axioms ZilberPink.Coordinates.ProjectiveModel.RegularInCharts.finite_whole_of_induced
#check ZilberPink.Coordinates.Variation.pullbackZilberPink_iff
#print axioms ZilberPink.Coordinates.Variation.pullbackZilberPink_iff
#check ZilberPink.Legendre.PeriodSquare.defined_of_infinite
#print axioms ZilberPink.Legendre.PeriodSquare.defined_of_infinite
#check ZilberPink.Legendre.PeriodSquare.proper_optimum_iff
#print axioms ZilberPink.Legendre.PeriodSquare.proper_optimum_iff
#check ZilberPink.Legendre.PeriodSquare.arithmeticCurves_iff_pullbacks
#print axioms ZilberPink.Legendre.PeriodSquare.arithmeticCurves_iff_pullbacks
#check ZilberPink.Legendre.PeriodSquare.finiteOptima_nonarithmetic
#print axioms ZilberPink.Legendre.PeriodSquare.finiteOptima_nonarithmetic
#check ZilberPink.Legendre.algebraic_deRhamMap
#print axioms ZilberPink.Legendre.algebraic_deRhamMap
#check ZilberPink.Legendre.Parameter.algebraic_hodgeMap
#print axioms ZilberPink.Legendre.Parameter.algebraic_hodgeMap
#check ZilberPink.Legendre.Parameter.algebraic_eulerMap
#print axioms ZilberPink.Legendre.Parameter.algebraic_eulerMap
#check ZilberPink.Legendre.PeriodSquare.Graph.algebraic_derivatives
#print axioms ZilberPink.Legendre.PeriodSquare.Graph.algebraic_derivatives
#check ZilberPink.Legendre.Absolute.hodge_endomorphism
#print axioms ZilberPink.Legendre.Absolute.hodge_endomorphism
#check ZilberPink.Legendre.Absolute.tensor_product
#print axioms ZilberPink.Legendre.Absolute.tensor_product
#check ZilberPink.Legendre.Absolute.adjoint
#print axioms ZilberPink.Legendre.Absolute.adjoint
#check ZilberPink.Legendre.Absolute.cmField_conjugate
#print axioms ZilberPink.Legendre.Absolute.cmField_conjugate
#check ZilberPink.Legendre.Absolute.cmField_finrank
#print axioms ZilberPink.Legendre.Absolute.cmField_finrank
#check ZilberPink.Legendre.Absolute.endomorphism_field
#print axioms ZilberPink.Legendre.Absolute.endomorphism_field
#check ZilberPink.Legendre.Absolute.periodMatch_conjugate
#print axioms ZilberPink.Legendre.Absolute.periodMatch_conjugate
#check ZilberPink.Legendre.Absolute.periodMatch_iff_field_eq
#print axioms ZilberPink.Legendre.Absolute.periodMatch_iff_field_eq
#check ZilberPink.Precision.Locus.MaximalSystem.FineSheet.of_covering
#print axioms ZilberPink.Precision.Locus.MaximalSystem.FineSheet.of_covering
#check ZilberPink.Precision.Locus.MaximalSystem.CoarseBox.returns_of_covering
#print axioms ZilberPink.Precision.Locus.MaximalSystem.CoarseBox.returns_of_covering
#check ZilberPink.Precision.Locus.MaximalSystem.disk_returns_on_covering
#print axioms ZilberPink.Precision.Locus.MaximalSystem.disk_returns_on_covering
#check ZilberPink.Precision.Locus.MaximalSystem.exists_recentered_coarseBox
#print axioms ZilberPink.Precision.Locus.MaximalSystem.exists_recentered_coarseBox
#check ZilberPink.Precision.Locus.MaximalSystem.exists_separatedAt_in
#print axioms ZilberPink.Precision.Locus.MaximalSystem.exists_separatedAt_in
#check ZilberPink.Precision.Locus.MaximalSystem.constant_of_real_max
#print axioms ZilberPink.Precision.Locus.MaximalSystem.constant_of_real_max
#check ZilberPink.Precision.Locus.MaximalSystem.reachable_cover_returns
#print axioms ZilberPink.Precision.Locus.MaximalSystem.reachable_cover_returns
#check ZilberPink.Precision.Locus.MaximalSystem.exists_reachable_box
#print axioms ZilberPink.Precision.Locus.MaximalSystem.exists_reachable_box
#check ZilberPink.Precision.Locus.MaximalSystem.coord_lower_of_reached
#print axioms ZilberPink.Precision.Locus.MaximalSystem.coord_lower_of_reached
#check ZilberPink.Precision.Locus.MaximalSystem.exists_defining_field
#print axioms ZilberPink.Precision.Locus.MaximalSystem.exists_defining_field
#check ZilberPink.Precision.RealSampling.exists_component_sample
#print axioms ZilberPink.Precision.RealSampling.exists_component_sample
#check ZilberPink.Precision.RealSampling.exists_complex_sample
#print axioms ZilberPink.Precision.RealSampling.exists_complex_sample
#check ZilberPink.Legendre.Coupled.Relations.intertwiner
#print axioms ZilberPink.Legendre.Coupled.Relations.intertwiner
#check ZilberPink.Legendre.match_of_equal_rank
#print axioms ZilberPink.Legendre.match_of_equal_rank
#check ZilberPink.Legendre.pointRank_le_one_iff
#print axioms ZilberPink.Legendre.pointRank_le_one_iff
#check ZilberPink.Legendre.rational_match_on_plot
#print axioms ZilberPink.Legendre.rational_match_on_plot
#check ZilberPink.Legendre.Parameter.domain_le_one_iff_match
#print axioms ZilberPink.Legendre.Parameter.domain_le_one_iff_match
#check ZilberPink.Legendre.PeriodSquare.graph_of_match
#print axioms ZilberPink.Legendre.PeriodSquare.graph_of_match
#check ZilberPink.Legendre.periodMatch_invariant
#print axioms ZilberPink.Legendre.periodMatch_invariant
#check ZilberPink.Legendre.Parameter.pairRank_eq
#print axioms ZilberPink.Legendre.Parameter.pairRank_eq
#check ZilberPink.Legendre.pairRank_invariant
#print axioms ZilberPink.Legendre.pairRank_invariant
#check ZilberPink.Coordinates.Variation.special_defined_of_rank_invariant
#print axioms ZilberPink.Coordinates.Variation.special_defined_of_rank_invariant
#check ZilberPink.Coordinates.Variation.optimum_defined_of_rank_invariant
#print axioms ZilberPink.Coordinates.Variation.optimum_defined_of_rank_invariant
#check ZilberPink.Legendre.PeriodMatch.algebraic_iff
#print axioms ZilberPink.Legendre.PeriodMatch.algebraic_iff
#check ZilberPink.Legendre.Parameter.pair_special_defined
#print axioms ZilberPink.Legendre.Parameter.pair_special_defined
#check ZilberPink.Legendre.Parameter.pair_optimum_defined
#print axioms ZilberPink.Legendre.Parameter.pair_optimum_defined
#check ZilberPink.Legendre.PeriodSquare.special_defined
#print axioms ZilberPink.Legendre.PeriodSquare.special_defined
#check ZilberPink.Legendre.PeriodSquare.optimum_defined
#print axioms ZilberPink.Legendre.PeriodSquare.optimum_defined
#check ZilberPink.Legendre.PeriodSquare.domain_le_one_iff
#print axioms ZilberPink.Legendre.PeriodSquare.domain_le_one_iff
#check ZilberPink.Legendre.PeriodSquare.domain_zero_iff
#print axioms ZilberPink.Legendre.PeriodSquare.domain_zero_iff
#check ZilberPink.Legendre.PeriodSquare.special_iff
#print axioms ZilberPink.Legendre.PeriodSquare.special_iff
#check ZilberPink.Coordinates.MTQuotient.Compatible.l_grade
#print axioms ZilberPink.Coordinates.MTQuotient.Compatible.l_grade
#check ZilberPink.Legendre.Factors.Decomposition.joint_lie
#print axioms ZilberPink.Legendre.Factors.Decomposition.joint_lie
#check ZilberPink.Legendre.Factors.Decomposition.intersects
#print axioms ZilberPink.Legendre.Factors.Decomposition.intersects
#check ZilberPink.Legendre.Factors.Decomposition.orbit_rank
#print axioms ZilberPink.Legendre.Factors.Decomposition.orbit_rank
#check ZilberPink.Legendre.Factors.rank_in_markings
#print axioms ZilberPink.Legendre.Factors.rank_in_markings
#check ZilberPink.Legendre.Factors.Parameters.rank_conjugate
#print axioms ZilberPink.Legendre.Factors.Parameters.rank_conjugate
#check ZilberPink.Legendre.Factors.Parameters.special_defined
#print axioms ZilberPink.Legendre.Factors.Parameters.special_defined
#check ZilberPink.Legendre.Factors.Parameters.optimum_defined
#print axioms ZilberPink.Legendre.Factors.Parameters.optimum_defined
#check ZilberPink.Legendre.Factors.Parameters.power_special_defined
#print axioms ZilberPink.Legendre.Factors.Parameters.power_special_defined
#check ZilberPink.Legendre.Factors.Parameters.power_optimum_defined
#print axioms ZilberPink.Legendre.Factors.Parameters.power_optimum_defined
#check ZilberPink.Legendre.Factors.exists_pattern
#print axioms ZilberPink.Legendre.Factors.exists_pattern
#check ZilberPink.Legendre.Factors.Parameters.domain_pattern
#print axioms ZilberPink.Legendre.Factors.Parameters.domain_pattern
#check ZilberPink.Legendre.Factors.Pattern.finite_fiber
#print axioms ZilberPink.Legendre.Factors.Pattern.finite_fiber
#check ZilberPink.Legendre.Factors.Parameters.special_iff_dimension
#print axioms ZilberPink.Legendre.Factors.Parameters.special_iff_dimension
#check ZilberPink.Legendre.Factors.Parameters.special_iff_pattern
#print axioms ZilberPink.Legendre.Factors.Parameters.special_iff_pattern
#check ZilberPink.Legendre.Factors.standard_power_special_iff_pattern
#print axioms ZilberPink.Legendre.Factors.standard_power_special_iff_pattern
#check ZilberPink.Legendre.Factors.standard_power_optimum_defined
#print axioms ZilberPink.Legendre.Factors.standard_power_optimum_defined
#check ZilberPink.Legendre.Factors.Separates.power_period_eq_dim
#print axioms ZilberPink.Legendre.Factors.Separates.power_period_eq_dim
#check ZilberPink.Legendre.Factors.standard_power_period
#print axioms ZilberPink.Legendre.Factors.standard_power_period
#check ZilberPink.Legendre.Factors.standard_power_numerical_empty
#print axioms ZilberPink.Legendre.Factors.standard_power_numerical_empty
#check ZilberPink.Legendre.Factors.regularParametersFinite_iff_line
#print axioms ZilberPink.Legendre.Factors.regularParametersFinite_iff_line
#check ZilberPink.Legendre.Factors.regularParametersFinite_iff_square
#print axioms ZilberPink.Legendre.Factors.regularParametersFinite_iff_square
#check ZilberPink.Legendre.Factors.regularParametersFinite_iff_defined
#print axioms ZilberPink.Legendre.Factors.regularParametersFinite_iff_defined
#check ZilberPink.Legendre.Factors.RegularParametersFinite.system
#print axioms ZilberPink.Legendre.Factors.RegularParametersFinite.system
#check ZilberPink.Legendre.PeriodSquare.power_rank_act
#print axioms ZilberPink.Legendre.PeriodSquare.power_rank_act
#check ZilberPink.Legendre.PeriodSquare.power_special_defined
#print axioms ZilberPink.Legendre.PeriodSquare.power_special_defined
#check ZilberPink.Legendre.PeriodSquare.power_optimum_defined
#print axioms ZilberPink.Legendre.PeriodSquare.power_optimum_defined
#check ZilberPink.Legendre.PeriodSquare.power_domain
#print axioms ZilberPink.Legendre.PeriodSquare.power_domain
#check ZilberPink.Legendre.PeriodSquare.power_special_iff_pattern
#print axioms ZilberPink.Legendre.PeriodSquare.power_special_iff_pattern
#check ZilberPink.Legendre.PeriodSquare.power_period_of_special
#print axioms ZilberPink.Legendre.PeriodSquare.power_period_of_special
#check ZilberPink.Legendre.PeriodSquare.power_period
#print axioms ZilberPink.Legendre.PeriodSquare.power_period
#check ZilberPink.Legendre.PeriodSquare.power_numerical_empty
#print axioms ZilberPink.Legendre.PeriodSquare.power_numerical_empty
#check ZilberPink.Coordinates.AffinePrincipal.productIso
#print axioms ZilberPink.Coordinates.AffinePrincipal.productIso
#check ZilberPink.Coordinates.AffinePrincipal.powerIso
#print axioms ZilberPink.Coordinates.AffinePrincipal.powerIso
#check ZilberPink.Coordinates.Variation.productSum_period_product
#print axioms ZilberPink.Coordinates.Variation.productSum_period_product
#check ZilberPink.Coordinates.Variation.productSum_monodromyDimension
#print axioms ZilberPink.Coordinates.Variation.productSum_monodromyDimension
#check ZilberPink.Coordinates.ModelObj.joint_monodromyDimension_eq_rank
#print axioms ZilberPink.Coordinates.ModelObj.joint_monodromyDimension_eq_rank
#check ZilberPink.Coordinates.ModelObj.joint_period
#print axioms ZilberPink.Coordinates.ModelObj.joint_period
#check ZilberPink.Coordinates.ModelObj.ordinaryPower_immersive
#print axioms ZilberPink.Coordinates.ModelObj.ordinaryPower_immersive
#check ZilberPink.Coordinates.AffinePrincipal.range_of_iso
#print axioms ZilberPink.Coordinates.AffinePrincipal.range_of_iso
#check ZilberPink.Coordinates.AffinePrincipal.ordinaryPower_openOrbitBound
#print axioms ZilberPink.Coordinates.AffinePrincipal.ordinaryPower_openOrbitBound
#check ZilberPink.Coordinates.AffineSingleBound.points
#print axioms ZilberPink.Coordinates.AffineSingleBound.points
#check ZilberPink.Coordinates.AffinePrincipal.ordinaryPower_openPointBound
#print axioms ZilberPink.Coordinates.AffinePrincipal.ordinaryPower_openPointBound
#check ZilberPink.Belyi.exists_polynomial
#print axioms ZilberPink.Belyi.exists_polynomial
#check ZilberPink.Coordinates.AffineLine.exists_belyi
#print axioms ZilberPink.Coordinates.AffineLine.exists_belyi
#check ZilberPink.Coordinates.AffineLine.exists_belyi_projection
#print axioms ZilberPink.Coordinates.AffineLine.exists_belyi_projection
#check ZilberPink.Coordinates.threePointOptima_iff_arithmetic_curves
#print axioms ZilberPink.Coordinates.threePointOptima_iff_arithmetic_curves
#check ZilberPink.Coordinates.threePointOptima_iff_arithmetic_period_one
#print axioms ZilberPink.Coordinates.threePointOptima_iff_arithmetic_period_one
#check ZilberPink.Coordinates.threePointOptima_iff_exceptions
#print axioms ZilberPink.Coordinates.threePointOptima_iff_exceptions
#check ZilberPink.Coordinates.threePointOptima_iff_samples
#print axioms ZilberPink.Coordinates.threePointOptima_iff_samples
#check ZilberPink.Coordinates.rationalWholeTest_iff_threePoint_and_higher
#print axioms ZilberPink.Coordinates.rationalWholeTest_iff_threePoint_and_higher
#check ZilberPink.Legendre.Dilation.three_point_witness
#print axioms ZilberPink.Legendre.Dilation.three_point_witness
#print ZilberPink.Legendre.Matches
#print ZilberPink.Legendre.Corresponds
#print ZilberPink.Legendre.PeriodSquare.Graph
#print ZilberPink.Legendre.PeriodSquare.Graph.Vanishes
#print ZilberPink.Legendre.PeriodSquare.Graph.Rational
#print ZilberPink.Legendre.Dilation.slope
#check ZilberPink.Legendre.exceptional_algebraic
#print axioms ZilberPink.Legendre.exceptional_algebraic
#check ZilberPink.Legendre.exceptional_invariant
#print axioms ZilberPink.Legendre.exceptional_invariant
#check ZilberPink.Legendre.algebraic_of_quadratic
#print axioms ZilberPink.Legendre.algebraic_of_quadratic
#check ZilberPink.Legendre.Parameter.relation_defined
#print axioms ZilberPink.Legendre.Parameter.relation_defined
#check ZilberPink.Legendre.Parameter.subsingleton_simultaneous
#print axioms ZilberPink.Legendre.Parameter.subsingleton_simultaneous
#check ZilberPink.Legendre.Parameter.finite_complex_affine
#print axioms ZilberPink.Legendre.Parameter.finite_complex_affine
#check ZilberPink.Legendre.Parameter.moving_tests_iff_finite
#print axioms ZilberPink.Legendre.Parameter.moving_tests_iff_finite
#check ZilberPink.Legendre.pair_tests_iff_finite
#print axioms ZilberPink.Legendre.pair_tests_iff_finite
#check ZilberPink.Legendre.Corresponds.conjugate
#print axioms ZilberPink.Legendre.Corresponds.conjugate
#check ZilberPink.Legendre.Corresponds.conjugate_at_center
#print axioms ZilberPink.Legendre.Corresponds.conjugate_at_center
#check ZilberPink.Legendre.Corresponds.recenter
#print axioms ZilberPink.Legendre.Corresponds.recenter
#check ZilberPink.Legendre.RationalCorresponds.recover
#print axioms ZilberPink.Legendre.RationalCorresponds.recover
#check ZilberPink.Legendre.Dilation.bad_algebraic
#print axioms ZilberPink.Legendre.Dilation.bad_algebraic
#check ZilberPink.Legendre.Dilation.transcendental_locus
#print axioms ZilberPink.Legendre.Dilation.transcendental_locus
#check ZilberPink.Legendre.Dilation.transcendental_zilberPink
#print axioms ZilberPink.Legendre.Dilation.transcendental_zilberPink
#check ZilberPink.Legendre.Dilation.transcendental_slope
#print axioms ZilberPink.Legendre.Dilation.transcendental_slope
#check ZilberPink.Legendre.Dilation.liouville_zilberPink
#print axioms ZilberPink.Legendre.Dilation.liouville_zilberPink
#check ZilberPink.Legendre.PeriodSquare.graph_of_exceptional
#print axioms ZilberPink.Legendre.PeriodSquare.graph_of_exceptional
#check ZilberPink.Legendre.PeriodSquare.countable_intersectionValues
#print axioms ZilberPink.Legendre.PeriodSquare.countable_intersectionValues
#check ZilberPink.Legendre.PeriodSquare.Graph.covered
#print axioms ZilberPink.Legendre.PeriodSquare.Graph.covered
#check ZilberPink.Legendre.PeriodSquare.Graph.proper
#print axioms ZilberPink.Legendre.PeriodSquare.Graph.proper
#check ZilberPink.Legendre.PeriodSquare.Graph.rational_of_simple
#print axioms ZilberPink.Legendre.PeriodSquare.Graph.rational_of_simple
#check ZilberPink.Legendre.PeriodSquare.Graph.rational_iff
#print axioms ZilberPink.Legendre.PeriodSquare.Graph.rational_iff
#check ZilberPink.Legendre.PeriodSquare.Graph.conjugate_rational
#print axioms ZilberPink.Legendre.PeriodSquare.Graph.conjugate_rational
#check ZilberPink.Legendre.PeriodSquare.Graph.dimension_special
#print axioms ZilberPink.Legendre.PeriodSquare.Graph.dimension_special
#check ZilberPink.Legendre.PeriodSquare.Graph.definedOverAlgebraics
#print axioms ZilberPink.Legendre.PeriodSquare.Graph.definedOverAlgebraics
#check ZilberPink.Legendre.PeriodSquare.Graph.algebraic_of_mem_hull
#print axioms ZilberPink.Legendre.PeriodSquare.Graph.algebraic_of_mem_hull
#check ZilberPink.Legendre.PeriodSquare.Graph.algebraic_iff
#print axioms ZilberPink.Legendre.PeriodSquare.Graph.algebraic_iff
#check ZilberPink.BoxHilbert.Good.polynomial
#print axioms ZilberPink.BoxHilbert.Good.polynomial
#check ZilberPink.BoxHilbert.solve
#print axioms ZilberPink.BoxHilbert.solve
#check ZilberPink.BoxHilbert.Box.returns
#print axioms ZilberPink.BoxHilbert.Box.returns
#check ZilberPink.BoxHilbert.ball_returns
#print axioms ZilberPink.BoxHilbert.ball_returns
#check ZilberPink.Precision.Locus.MaximalSystem.box_returns
#print axioms ZilberPink.Precision.Locus.MaximalSystem.box_returns
#check ZilberPink.Precision.Locus.MaximalSystem.exists_coarseBox
#print axioms ZilberPink.Precision.Locus.MaximalSystem.exists_coarseBox
#check ZilberPink.Precision.Locus.MaximalSystem.CoarseBox.returns
#print axioms ZilberPink.Precision.Locus.MaximalSystem.CoarseBox.returns
#check ZilberPink.Legendre.Matches.proportional
#print axioms ZilberPink.Legendre.Matches.proportional
#check ZilberPink.Legendre.MatchGerm.along
#print axioms ZilberPink.Legendre.MatchGerm.along
#check ZilberPink.Legendre.MatchGerm.signed_loop
#print axioms ZilberPink.Legendre.MatchGerm.signed_loop
#check ZilberPink.Coordinates.rational_of_irreducible_intertwiner
#print axioms ZilberPink.Coordinates.rational_of_irreducible_intertwiner
#check ZilberPink.Legendre.MatchGerm.rational
#print axioms ZilberPink.Legendre.MatchGerm.rational
#check ZilberPink.Legendre.rational_match
#print axioms ZilberPink.Legendre.rational_match
#check ZilberPink.Legendre.Matches.pointRank_le
#print axioms ZilberPink.Legendre.Matches.pointRank_le
#check ZilberPink.Legendre.MatchGerm.orbits
#print axioms ZilberPink.Legendre.MatchGerm.orbits
#check ZilberPink.Legendre.domain_le_of_match
#print axioms ZilberPink.Legendre.domain_le_of_match
#check ZilberPink.Legendre.PlaneGraph.graph_of_equation
#print axioms ZilberPink.Legendre.PlaneGraph.graph_of_equation
#check ZilberPink.Legendre.rational_of_corresponds
#print axioms ZilberPink.Legendre.rational_of_corresponds
#check ZilberPink.Legendre.domain_le_of_corresponds
#print axioms ZilberPink.Legendre.domain_le_of_corresponds
#print ZilberPink.Coordinates.AnalyticZilberPink
#print ZilberPink.Coordinates.AnalyticFunctions.HasCoordinates
#print ZilberPink.Coordinates.Variation.atypicalBySheaf
#print ZilberPink.Coordinates.Variation.SheafDefect
#print ZilberPink.Coordinates.Variation.OrbitCoordinates
#print ZilberPink.Coordinates.Variation.periodSpace
#print ZilberPink.Coordinates.DomainQuotient.RelativeTest
#print ZilberPink.Coordinates.AnalyticFunctions.sections
#print ZilberPink.Legendre.K
#print ZilberPink.Legendre.tau
#print ZilberPink.Legendre.Parameter.charts
#print ZilberPink.Legendre.pair
#print ZilberPink.Legendre.exceptional
#print ZilberPink.Legendre.Dilation.poles
#print ZilberPink.Legendre.Dilation.system
#print ZilberPink.Legendre.Dilation.bad
#print ZilberPink.Legendre.Dilation.integral
#check ZilberPink.Coordinates.analyticZilberPink_iff_integral
#print axioms ZilberPink.Coordinates.analyticZilberPink_iff_integral
#check ZilberPink.Coordinates.analyticZilberPink_iff_moving
#print axioms ZilberPink.Coordinates.analyticZilberPink_iff_moving
#check ZilberPink.Coordinates.analyticZilberPink_of_jets
#print axioms ZilberPink.Coordinates.analyticZilberPink_of_jets
#check ZilberPink.Coordinates.analyticZilberPink_of_remaining
#print axioms ZilberPink.Coordinates.analyticZilberPink_of_remaining
#check ZilberPink.Coordinates.analyticZilberPink_small_or_full
#print axioms ZilberPink.Coordinates.analyticZilberPink_small_or_full
#check ZilberPink.Coordinates.noncompactGeometry
#print axioms ZilberPink.Coordinates.noncompactGeometry
#check ZilberPink.Coordinates.higherGeometryBeyondFiniteBoundary
#print axioms ZilberPink.Coordinates.higherGeometryBeyondFiniteBoundary
#check ZilberPink.Coordinates.UpperCharts.pointOrbitRank_zero_iff
#print axioms ZilberPink.Coordinates.UpperCharts.pointOrbitRank_zero_iff
#check ZilberPink.Coordinates.ProjectiveModel.SampleWindow.AffineSystem.exists_inner_extension
#print axioms ZilberPink.Coordinates.ProjectiveModel.SampleWindow.AffineSystem.exists_inner_extension
#check ZilberPink.Coordinates.WeightEstimate.continues_frame
#print axioms ZilberPink.Coordinates.WeightEstimate.continues_frame
#check ZilberPink.Coordinates.Variation.WindowGerm.agrees_graph
#print axioms ZilberPink.Coordinates.Variation.WindowGerm.agrees_graph
#check ZilberPink.Coordinates.Variation.WindowGraph.displaced
#print axioms ZilberPink.Coordinates.Variation.WindowGraph.displaced
#check ZilberPink.MovingPicard.exists_affine_extension
#print axioms ZilberPink.MovingPicard.exists_affine_extension
#check ZilberPink.Coordinates.AnalyticFunctions.test_iff_sections
#print axioms ZilberPink.Coordinates.AnalyticFunctions.test_iff_sections
#check ZilberPink.Coordinates.AnalyticFunctions.local_stalk
#print axioms ZilberPink.Coordinates.AnalyticFunctions.local_stalk
#check ZilberPink.Coordinates.AnalyticFunctions.reduced_stalk
#print axioms ZilberPink.Coordinates.AnalyticFunctions.reduced_stalk
#check ZilberPink.Coordinates.AnalyticFunctions.regular_iff_coordinates
#print axioms ZilberPink.Coordinates.AnalyticFunctions.regular_iff_coordinates
#check ZilberPink.Coordinates.AnalyticFunctions.regularAt_iff_coordinates
#print axioms ZilberPink.Coordinates.AnalyticFunctions.regularAt_iff_coordinates
#check ZilberPink.Coordinates.Variation.periodSpace_reduced
#print axioms ZilberPink.Coordinates.Variation.periodSpace_reduced
#check ZilberPink.Coordinates.Variation.holomorphic_iff_sections
#print axioms ZilberPink.Coordinates.Variation.holomorphic_iff_sections
#check ZilberPink.Coordinates.Variation.regular_iff_periodCoordinates
#print axioms ZilberPink.Coordinates.Variation.regular_iff_periodCoordinates
#check ZilberPink.Coordinates.Variation.orbitCoordinates_iff
#print axioms ZilberPink.Coordinates.Variation.orbitCoordinates_iff
#check ZilberPink.Coordinates.Variation.sheafDefect_iff
#print axioms ZilberPink.Coordinates.Variation.sheafDefect_iff
#check ZilberPink.Coordinates.Variation.atypicalBySheaf_eq
#print axioms ZilberPink.Coordinates.Variation.atypicalBySheaf_eq
#check ZilberPink.Coordinates.Variation.integral_atypical
#print axioms ZilberPink.Coordinates.Variation.integral_atypical
#check ZilberPink.Legendre.analytic_K
#print axioms ZilberPink.Legendre.analytic_K
#check ZilberPink.Legendre.ode_K
#print axioms ZilberPink.Legendre.ode_K
#check ZilberPink.Legendre.tau_upper
#print axioms ZilberPink.Legendre.tau_upper
#check ZilberPink.Legendre.tau_deriv_ne
#print axioms ZilberPink.Legendre.tau_deriv_ne
#check ZilberPink.Legendre.translation_integral
#print axioms ZilberPink.Legendre.translation_integral
#check ZilberPink.Legendre.Patch.ode_sol
#print axioms ZilberPink.Legendre.Patch.ode_sol
#check ZilberPink.Legendre.Patch.independent
#print axioms ZilberPink.Legendre.Patch.independent
#check ZilberPink.Legendre.Parameter.comparison_transition
#print axioms ZilberPink.Legendre.Parameter.comparison_transition
#check ZilberPink.Legendre.shiftedRealization_filtration
#print axioms ZilberPink.Legendre.shiftedRealization_filtration
#check ZilberPink.Legendre.usual_period
#print axioms ZilberPink.Legendre.usual_period
#check ZilberPink.Legendre.usual_domain
#print axioms ZilberPink.Legendre.usual_domain
#check ZilberPink.Legendre.usual_zilberPink
#print axioms ZilberPink.Legendre.usual_zilberPink
#check ZilberPink.Legendre.first_loop
#print axioms ZilberPink.Legendre.first_loop
#check ZilberPink.Legendre.second_loop
#print axioms ZilberPink.Legendre.second_loop
#check ZilberPink.Legendre.pair_ranks
#print axioms ZilberPink.Legendre.pair_ranks
#check ZilberPink.Legendre.moving_input
#print axioms ZilberPink.Legendre.moving_input
#check ZilberPink.Legendre.pair_numerical_iff
#print axioms ZilberPink.Legendre.pair_numerical_iff
#check ZilberPink.Legendre.pair_jetTests_iff
#print axioms ZilberPink.Legendre.pair_jetTests_iff
#check ZilberPink.Legendre.pairMoving_pointTests_iff
#print axioms ZilberPink.Legendre.pairMoving_pointTests_iff
#check ZilberPink.Legendre.countable_exceptional
#print axioms ZilberPink.Legendre.countable_exceptional
#check ZilberPink.Legendre.Parameter.realization_of_distinct_ends
#print axioms ZilberPink.Legendre.Parameter.realization_of_distinct_ends
#check ZilberPink.Legendre.Parameter.movingRealization_filtration
#print axioms ZilberPink.Legendre.Parameter.movingRealization_filtration
#check ZilberPink.Legendre.Parameter.movingRealization_bracket
#print axioms ZilberPink.Legendre.Parameter.movingRealization_bracket
#check ZilberPink.Legendre.Parameter.moving_pointTests_iff
#print axioms ZilberPink.Legendre.Parameter.moving_pointTests_iff
#check ZilberPink.Legendre.Dilation.moving_pointTests_iff
#print axioms ZilberPink.Legendre.Dilation.moving_pointTests_iff
#check ZilberPink.Legendre.Dilation.countable_bad
#print axioms ZilberPink.Legendre.Dilation.countable_bad
#check ZilberPink.Legendre.Dilation.exists_good
#print axioms ZilberPink.Legendre.Dilation.exists_good
#check ZilberPink.Legendre.Dilation.rank_zero
#print axioms ZilberPink.Legendre.Dilation.rank_zero
#check ZilberPink.Legendre.Dilation.period
#print axioms ZilberPink.Legendre.Dilation.period
#check ZilberPink.Legendre.Dilation.domain
#print axioms ZilberPink.Legendre.Dilation.domain
#check ZilberPink.Legendre.Dilation.numerical
#print axioms ZilberPink.Legendre.Dilation.numerical
#check ZilberPink.Legendre.Dilation.locus_eq
#print axioms ZilberPink.Legendre.Dilation.locus_eq
#check ZilberPink.Legendre.Dilation.zilberPink
#print axioms ZilberPink.Legendre.Dilation.zilberPink
#check ZilberPink.Legendre.Dilation.integral_ranks
#print axioms ZilberPink.Legendre.Dilation.integral_ranks
#check ZilberPink.Legendre.Dilation.integral_finite
#print axioms ZilberPink.Legendre.Dilation.integral_finite
#check ZilberPink.Legendre.Dilation.analytic_finite
#print axioms ZilberPink.Legendre.Dilation.analytic_finite
#check ZilberPink.Legendre.Dilation.exists_integral
#print axioms ZilberPink.Legendre.Dilation.exists_integral
#check ZilberPink.Precision.DiskMoments.Positive.distribution
#print axioms ZilberPink.Precision.DiskMoments.Positive.distribution
#check ZilberPink.Precision.DiskMoments.FieldCover.exists_system
#print axioms ZilberPink.Precision.DiskMoments.FieldCover.exists_system
#check ZilberPink.Precision.DiskMoments.FieldCover.degree_of_marked
#print axioms ZilberPink.Precision.DiskMoments.FieldCover.degree_of_marked
#check ZilberPink.Precision.DiskMoments.FieldCover.Affine.exists_field
#print axioms ZilberPink.Precision.DiskMoments.FieldCover.Affine.exists_field
#check ZilberPink.Precision.DiskMoments.FieldCover.Affine.Projects.moment_lower
#print axioms ZilberPink.Precision.DiskMoments.FieldCover.Affine.Projects.moment_lower
#check ZilberPink.Precision.DiskMoments.FieldCover.Heights.arithmetic_eq
#print axioms ZilberPink.Precision.DiskMoments.FieldCover.Heights.arithmetic_eq
#check ZilberPink.Precision.DiskMoments.FieldCover.Heights.Samples.lower
#print axioms ZilberPink.Precision.DiskMoments.FieldCover.Heights.Samples.lower
#check ZilberPink.Precision.DiskMoments.FieldCover.Affine.realizes
#print axioms ZilberPink.Precision.DiskMoments.FieldCover.Affine.realizes
#check ZilberPink.Precision.DiskMoments.FieldCover.Adelic.lifted
#print axioms ZilberPink.Precision.DiskMoments.FieldCover.Adelic.lifted
#check ZilberPink.Precision.DiskMoments.FieldCover.Adelic.tuple_eq
#print axioms ZilberPink.Precision.DiskMoments.FieldCover.Adelic.tuple_eq
#check ZilberPink.Precision.DiskMoments.FieldCover.Adelic.RationalSpecialization.heightSampling
#print axioms ZilberPink.Precision.DiskMoments.FieldCover.Adelic.RationalSpecialization.heightSampling
#check ZilberPink.Precision.Locus.MaximalSystem.exists_fiberSupport
#print axioms ZilberPink.Precision.Locus.MaximalSystem.exists_fiberSupport
#check ZilberPink.Precision.Locus.MaximalSystem.disk_returns_of_heightSampling
#print axioms ZilberPink.Precision.Locus.MaximalSystem.disk_returns_of_heightSampling
#check ZilberPink.Precision.Locus.MaximalSystem.disk_returns_of_specialization
#print axioms ZilberPink.Precision.Locus.MaximalSystem.disk_returns_of_specialization
#check ZilberPink.Tannakian.pow_eq_zero_of_power_traces
#print axioms ZilberPink.Tannakian.pow_eq_zero_of_power_traces
#check ZilberPink.Tannakian.power_annihilator
#print axioms ZilberPink.Tannakian.power_annihilator
#check ZilberPink.Tannakian.finite_characters_of_power
#print axioms ZilberPink.Tannakian.finite_characters_of_power
#check ZilberPink.Coordinates.Variation.finite_dyadic_iff_power
#print axioms ZilberPink.Coordinates.Variation.finite_dyadic_iff_power
#check ZilberPink.Coordinates.Variation.finite_dyadic_of_joint_restriction
#print axioms ZilberPink.Coordinates.Variation.finite_dyadic_of_joint_restriction
#check ZilberPink.Coordinates.Variation.finite_dyadic_of_regular_restriction
#print axioms ZilberPink.Coordinates.Variation.finite_dyadic_of_regular_restriction
#check ZilberPink.Coordinates.Variation.finite_dyadic_of_virtual_tensor
#print axioms ZilberPink.Coordinates.Variation.finite_dyadic_of_virtual_tensor
#check ZilberPink.Coordinates.AffineLine.exists_arithmeticAdjoint_of_virtual_rigid_tensor
#print axioms ZilberPink.Coordinates.AffineLine.exists_arithmeticAdjoint_of_virtual_rigid_tensor
#check ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.exists_arithmeticAdjoint_of_joint_restriction
#print axioms ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.exists_arithmeticAdjoint_of_joint_restriction
#check ZilberPink.Coordinates.Variation.MonodromySplit.finite_acts_kernel
#print axioms ZilberPink.Coordinates.Variation.MonodromySplit.finite_acts_kernel
#check ZilberPink.Coordinates.Variation.MonodromySplit.finite_adjoint_values
#print axioms ZilberPink.Coordinates.Variation.MonodromySplit.finite_adjoint_values
#check ZilberPink.Coordinates.Variation.MonodromySplit.exists_moving_conjugator
#print axioms ZilberPink.Coordinates.Variation.MonodromySplit.exists_moving_conjugator
#check ZilberPink.Coordinates.Variation.MonodromySplit.finite_dyadic_moving_iff
#print axioms ZilberPink.Coordinates.Variation.MonodromySplit.finite_dyadic_moving_iff
#check ZilberPink.Coordinates.AffineLine.hasAdjoint_iff_original_returns
#print axioms ZilberPink.Coordinates.AffineLine.hasAdjoint_iff_original_returns
#check ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.hasAdjoint_iff_finiteTrace
#print axioms ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.hasAdjoint_iff_finiteTrace
#check ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.hasAdjoint_iff_original_smallTraceReturns
#print axioms ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.hasAdjoint_iff_original_smallTraceReturns
#check ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.hasAdjoint_of_virtual_tensor
#print axioms ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.hasAdjoint_of_virtual_tensor
#check ZilberPink.Coordinates.FaithfulSpread.rational_extension_iff_original
#print axioms ZilberPink.Coordinates.FaithfulSpread.rational_extension_iff_original
#check ZilberPink.Coordinates.FaithfulSpread.dyadic_extension_iff_original
#print axioms ZilberPink.Coordinates.FaithfulSpread.dyadic_extension_iff_original
#check ZilberPink.Coordinates.FaithfulSpread.extensions_of_total_virtual_tensor
#print axioms ZilberPink.Coordinates.FaithfulSpread.extensions_of_total_virtual_tensor
#check ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.eventually_uniform_adjoint_packets
#print axioms ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.eventually_uniform_adjoint_packets
#check ZilberPink.Tannakian.annihilator_of_induction
#print axioms ZilberPink.Tannakian.annihilator_of_induction
#check ZilberPink.Coordinates.DirectImage.Charts.generates_dyadic
#print axioms ZilberPink.Coordinates.DirectImage.Charts.generates_dyadic
#check ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.finiteTrace_iff_push
#print axioms ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.finiteTrace_iff_push
#check ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.hasAdjoint_iff_push_returns
#print axioms ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.hasAdjoint_iff_push_returns
#check ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.hasAdjoint_iff_push_moving_returns
#print axioms ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.hasAdjoint_iff_push_moving_returns
#check ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.hasAdjoint_iff_push
#print axioms ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.hasAdjoint_iff_push
#check ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.hasAdjoint_iff_original_packets
#print axioms ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.hasAdjoint_iff_original_packets
#check ZilberPink.Coordinates.RationalGroup.squareZero_mem_lie
#print axioms ZilberPink.Coordinates.RationalGroup.squareZero_mem_lie
#check ZilberPink.Coordinates.Transvection.axis_full
#print axioms ZilberPink.Coordinates.Transvection.axis_full
#check ZilberPink.Coordinates.Variation.independent_unipotent_lie
#print axioms ZilberPink.Coordinates.Variation.independent_unipotent_lie
#check ZilberPink.Coordinates.Variation.independent_unipotent_derived
#print axioms ZilberPink.Coordinates.Variation.independent_unipotent_derived
#check ZilberPink.Coordinates.Variation.independent_unipotent_ranks
#print axioms ZilberPink.Coordinates.Variation.independent_unipotent_ranks
#check ZilberPink.Coordinates.Variation.independent_unipotent_moving
#print axioms ZilberPink.Coordinates.Variation.independent_unipotent_moving
#check ZilberPink.Coordinates.Variation.irreducible_two_of_infinite
#print axioms ZilberPink.Coordinates.Variation.irreducible_two_of_infinite
#check ZilberPink.Coordinates.AffineLine.finite_traceOrbit_two_of_index
#print axioms ZilberPink.Coordinates.AffineLine.finite_traceOrbit_two_of_index
#check ZilberPink.Coordinates.Variation.directSum_orbit_of_intertwines
#print axioms ZilberPink.Coordinates.Variation.directSum_orbit_of_intertwines
#check ZilberPink.Legendre.Parameter.Affine.index
#print axioms ZilberPink.Legendre.Parameter.Affine.index
#check ZilberPink.Legendre.Parameter.Affine.hasAdjoint_pair
#print axioms ZilberPink.Legendre.Parameter.Affine.hasAdjoint_pair
#check ZilberPink.Legendre.Parameter.loop_of_distinct_branches
#print axioms ZilberPink.Legendre.Parameter.loop_of_distinct_branches
#check ZilberPink.Legendre.Parameter.ranks_of_distinct_branches
#print axioms ZilberPink.Legendre.Parameter.ranks_of_distinct_branches
#check ZilberPink.Legendre.Parameter.domain_of_same_branches
#print axioms ZilberPink.Legendre.Parameter.domain_of_same_branches
#check ZilberPink.Legendre.Parameter.numerical_locus_pair
#print axioms ZilberPink.Legendre.Parameter.numerical_locus_pair
#check ZilberPink.Legendre.Parameter.finite_affine_pair_iff
#print axioms ZilberPink.Legendre.Parameter.finite_affine_pair_iff
#check ZilberPink.Legendre.pair_adjoint
#print axioms ZilberPink.Legendre.pair_adjoint
#check ZilberPink.Legendre.pair_finite_iff
#print axioms ZilberPink.Legendre.pair_finite_iff
#check ZilberPink.Legendre.Dilation.independent_ranks
#print axioms ZilberPink.Legendre.Dilation.independent_ranks
#check ZilberPink.Legendre.Dilation.independent_moving
#print axioms ZilberPink.Legendre.Dilation.independent_moving
#check ZilberPink.Legendre.Dilation.hasAdjoint
#print axioms ZilberPink.Legendre.Dilation.hasAdjoint
#check ZilberPink.Legendre.Dilation.atypical_empty_iff
#print axioms ZilberPink.Legendre.Dilation.atypical_empty_iff
#check ZilberPink.Legendre.Dilation.center_atypical
#print axioms ZilberPink.Legendre.Dilation.center_atypical
#check ZilberPink.Legendre.Dilation.finite_iff_simultaneous
#print axioms ZilberPink.Legendre.Dilation.finite_iff_simultaneous
#check ZilberPink.Legendre.Dilation.moving_center_atypical
#print axioms ZilberPink.Legendre.Dilation.moving_center_atypical
#check ZilberPink.Legendre.Dilation.rational_witness
#print axioms ZilberPink.Legendre.Dilation.rational_witness
#print ZilberPink.Coordinates.IntegralZilberPink
#print ZilberPink.Coordinates.StalkVariation
#print ZilberPink.Coordinates.StalkVariation.atlas
#print ZilberPink.Coordinates.StalkVariation.Splits
#print ZilberPink.Coordinates.LatticeSheaf.LocalSystem
#print ZilberPink.Coordinates.LatticeSheaf.ConstantOn
#print ZilberPink.Coordinates.LatticeSheaf.Frames
#print ZilberPink.Coordinates.LatticeSheaf.ComplexStalk
#print ZilberPink.Coordinates.HorizontalSteps
#print ZilberPink.Coordinates.SheafVariation
#print ZilberPink.Coordinates.StalkOneLevel
#print ZilberPink.Coordinates.NumericalNonDensity
#print ZilberPink.Coordinates.ImmersiveNonDensity
#print ZilberPink.Coordinates.Variation.NonDenseOnSlices
#print ZilberPink.Coordinates.Variation.OpenOrbitBound
#print ZilberPink.Coordinates.MovingGenericBound
#print ZilberPink.Coordinates.MovingJetTests
#print ZilberPink.Coordinates.MovingImmersiveTests
#print ZilberPink.Coordinates.Variation.ContractsWith
#check ZilberPink.Coordinates.integralZilberPink_iff_stalk
#print axioms ZilberPink.Coordinates.integralZilberPink_iff_stalk
#check ZilberPink.Coordinates.integralZilberPink_iff_moving
#print axioms ZilberPink.Coordinates.integralZilberPink_iff_moving
#check ZilberPink.Coordinates.integralZilberPink_of_jets
#print axioms ZilberPink.Coordinates.integralZilberPink_of_jets
#check ZilberPink.Coordinates.integralZilberPink_small_or_full
#print axioms ZilberPink.Coordinates.integralZilberPink_small_or_full
#check ZilberPink.Coordinates.stalkZilberPink_iff
#print axioms ZilberPink.Coordinates.stalkZilberPink_iff
#check ZilberPink.Coordinates.stalkZilberPink_iff_one_level
#print axioms ZilberPink.Coordinates.stalkZilberPink_iff_one_level
#check ZilberPink.Coordinates.sheafZilberPink_iff
#print axioms ZilberPink.Coordinates.sheafZilberPink_iff
#check ZilberPink.Coordinates.zilberPink_iff_numerical_nondensity
#print axioms ZilberPink.Coordinates.zilberPink_iff_numerical_nondensity
#check ZilberPink.Coordinates.zilberPink_iff_immersive_nondensity
#print axioms ZilberPink.Coordinates.zilberPink_iff_immersive_nondensity
#check ZilberPink.Coordinates.zilberPink_iff_moving_generic_bound
#print axioms ZilberPink.Coordinates.zilberPink_iff_moving_generic_bound
#check ZilberPink.Coordinates.zilberPink_of_moving_jets
#print axioms ZilberPink.Coordinates.zilberPink_of_moving_jets
#check ZilberPink.Coordinates.LatticeSheaf.localSystem_iff_frames
#print axioms ZilberPink.Coordinates.LatticeSheaf.localSystem_iff_frames
#check ZilberPink.Coordinates.LatticeSheaf.Frames.iso
#print axioms ZilberPink.Coordinates.LatticeSheaf.Frames.iso
#check ZilberPink.Coordinates.LatticeSheaf.Frames.complex_change
#print axioms ZilberPink.Coordinates.LatticeSheaf.Frames.complex_change
#check ZilberPink.Coordinates.horizontalFrame_iff_sections
#print axioms ZilberPink.Coordinates.horizontalFrame_iff_sections
#check ZilberPink.Coordinates.Variation.toSheaf_variation
#print axioms ZilberPink.Coordinates.Variation.toSheaf_variation
#check ZilberPink.Coordinates.SheafVariation.latticeIso
#print axioms ZilberPink.Coordinates.SheafVariation.latticeIso
#check ZilberPink.Coordinates.SheafVariation.toStalk_charts
#print axioms ZilberPink.Coordinates.SheafVariation.toStalk_charts
#check ZilberPink.Coordinates.StalkVariation.exists_splitting
#print axioms ZilberPink.Coordinates.StalkVariation.exists_splitting
#check ZilberPink.Coordinates.StalkVariation.steps_recovered
#print axioms ZilberPink.Coordinates.StalkVariation.steps_recovered
#check ZilberPink.Coordinates.StalkVariation.form_recovered
#print axioms ZilberPink.Coordinates.StalkVariation.form_recovered
#check ZilberPink.Coordinates.StalkVariation.splitting_level
#print axioms ZilberPink.Coordinates.StalkVariation.splitting_level
#check ZilberPink.Coordinates.StalkVariation.splitting_period
#print axioms ZilberPink.Coordinates.StalkVariation.splitting_period
#check ZilberPink.Coordinates.StalkVariation.splitting_orbit
#print axioms ZilberPink.Coordinates.StalkVariation.splitting_orbit
#check ZilberPink.Coordinates.StalkVariation.splitting_singular
#print axioms ZilberPink.Coordinates.StalkVariation.splitting_singular
#check ZilberPink.Coordinates.StalkVariation.splitting_atypical
#print axioms ZilberPink.Coordinates.StalkVariation.splitting_atypical
#check ZilberPink.Coordinates.Variation.exists_open_fiber_bound
#print axioms ZilberPink.Coordinates.Variation.exists_open_fiber_bound
#check ZilberPink.Coordinates.Variation.finiteOptima_iff_nondense_pieces
#print axioms ZilberPink.Coordinates.Variation.finiteOptima_iff_nondense_pieces
#check ZilberPink.Coordinates.Variation.finiteOptima_iff_nondense_slices
#print axioms ZilberPink.Coordinates.Variation.finiteOptima_iff_nondense_slices
#check ZilberPink.Coordinates.Variation.period_eq_iff_same_contractions
#print axioms ZilberPink.Coordinates.Variation.period_eq_iff_same_contractions
#check ZilberPink.Coordinates.Variation.period_eq_of_loop_trace
#print axioms ZilberPink.Coordinates.Variation.period_eq_of_loop_trace
#check ZilberPink.Coordinates.Variation.MonodromySplit.moving_period
#print axioms ZilberPink.Coordinates.Variation.MonodromySplit.moving_period
#check ZilberPink.Coordinates.Variation.MonodromySplit.bound_of_samples
#print axioms ZilberPink.Coordinates.Variation.MonodromySplit.bound_of_samples
#check ZilberPink.Coordinates.Variation.MonodromySplit.finiteOptima_of_movingRealization
#print axioms ZilberPink.Coordinates.Variation.MonodromySplit.finiteOptima_of_movingRealization
#check ZilberPink.Coordinates.AffineLine.dyadicCharacter_meridian
#print axioms ZilberPink.Coordinates.AffineLine.dyadicCharacter_meridian
#check ZilberPink.Coordinates.AffineLine.invariant_rank_two
#print axioms ZilberPink.Coordinates.AffineLine.invariant_rank_two
#check ZilberPink.Coordinates.AffineLine.finite_traceOrbit_of_index
#print axioms ZilberPink.Coordinates.AffineLine.finite_traceOrbit_of_index
#check ZilberPink.Coordinates.AffineLine.exists_arithmeticAdjoint_of_index
#print axioms ZilberPink.Coordinates.AffineLine.exists_arithmeticAdjoint_of_index
#check ZilberPink.Coordinates.AffineLine.exists_arithmeticAdjoint_rank_two
#print axioms ZilberPink.Coordinates.AffineLine.exists_arithmeticAdjoint_rank_two
#check ZilberPink.Coordinates.AffineLine.invariant_of_reflection
#print axioms ZilberPink.Coordinates.AffineLine.invariant_of_reflection
#check ZilberPink.Coordinates.AffineLine.exists_arithmeticAdjoint_of_reflection
#print axioms ZilberPink.Coordinates.AffineLine.exists_arithmeticAdjoint_of_reflection
#check ZilberPink.Coordinates.AffineLine.exists_arithmeticAdjoint_of_rigid_tensor
#print axioms ZilberPink.Coordinates.AffineLine.exists_arithmeticAdjoint_of_rigid_tensor
#check ZilberPink.Scott.Circuit.similar
#print axioms ZilberPink.Scott.Circuit.similar
#check ZilberPink.Scott.finite_similarity
#print axioms ZilberPink.Scott.finite_similarity
#check ZilberPink.Scott.exists_meridianCircuit
#print axioms ZilberPink.Scott.exists_meridianCircuit
#check ZilberPink.Reflection.moments
#print axioms ZilberPink.Reflection.moments
#check ZilberPink.Tannakian.finite_traceOrbit_iff_fg
#print axioms ZilberPink.Tannakian.finite_traceOrbit_iff_fg
#check ZilberPink.Tannakian.TensorSubquotient.character_mem
#print axioms ZilberPink.Tannakian.TensorSubquotient.character_mem
#check ZilberPink.Coordinates.Variation.finite_dyadic_of_character
#print axioms ZilberPink.Coordinates.Variation.finite_dyadic_of_character
#check ZilberPink.Coordinates.Variation.finite_dyadic_of_regular
#print axioms ZilberPink.Coordinates.Variation.finite_dyadic_of_regular
#check ZilberPink.Coordinates.Variation.finite_dyadic_of_tensor
#print axioms ZilberPink.Coordinates.Variation.finite_dyadic_of_tensor
#check ZilberPink.Coordinates.Variation.no_chartSectorJets_of_optimal
#print axioms ZilberPink.Coordinates.Variation.no_chartSectorJets_of_optimal
#check ZilberPink.Coordinates.Variation.HasDisplacedJets.chartSectorJets
#print axioms ZilberPink.Coordinates.Variation.HasDisplacedJets.chartSectorJets
#check ZilberPink.Coordinates.Variation.WindowGraph.displaced
#print axioms ZilberPink.Coordinates.Variation.WindowGraph.displaced
#check ZilberPink.Coordinates.DiskMetric.exists_grade_distance
#print axioms ZilberPink.Coordinates.DiskMetric.exists_grade_distance
#check ZilberPink.Coordinates.ModelObj.finite_descent_of_displaced_jets
#print axioms ZilberPink.Coordinates.ModelObj.finite_descent_of_displaced_jets
#check ZilberPink.Coordinates.atypicalLocus_of_sheet_jets
#print axioms ZilberPink.Coordinates.atypicalLocus_of_sheet_jets
#check ZilberPink.Coordinates.atypicalLocus_of_point_witness_jets
#print axioms ZilberPink.Coordinates.atypicalLocus_of_point_witness_jets
#check ZilberPink.Precision.DiskObstruction.exists_threshold
#print axioms ZilberPink.Precision.DiskObstruction.exists_threshold
#check ZilberPink.Precision.DiskObstruction.no_small_section
#print axioms ZilberPink.Precision.DiskObstruction.no_small_section
#check ZilberPink.Precision.DiskObstruction.exists_projective_saving
#print axioms ZilberPink.Precision.DiskObstruction.exists_projective_saving
#check ZilberPink.Precision.DiskMoments.exists_moments
#print axioms ZilberPink.Precision.DiskMoments.exists_moments
#check ZilberPink.Precision.Locus.MaximalSystem.exists_fineDegree
#print axioms ZilberPink.Precision.Locus.MaximalSystem.exists_fineDegree
#check ZilberPink.Precision.Locus.MaximalSystem.disk_returns_of_realization
#print axioms ZilberPink.Precision.Locus.MaximalSystem.disk_returns_of_realization
#check ZilberPink.Precision.Locus.MaximalSystem.exists_affine_cover_returns
#print axioms ZilberPink.Precision.Locus.MaximalSystem.exists_affine_cover_returns
#check ZilberPink.Precision.Locus.MaximalSystem.moderate_affine_cover_returns
#print axioms ZilberPink.Precision.Locus.MaximalSystem.moderate_affine_cover_returns
#print ZilberPink.Coordinates.ZilberPinkConjecture
#print ZilberPink.Coordinates.Variation.atypicalByDimension
#print ZilberPink.Coordinates.Variation.GeometricDefect
#print ZilberPink.Coordinates.Variation.RegularOrbit
#print ZilberPink.Coordinates.Variation.DomainGeometry
#print ZilberPink.Coordinates.SingularPreimages
#print ZilberPink.Coordinates.DominantCrossings
#print ZilberPink.Coordinates.ArcResolution.Resolves
#print ZilberPink.Coordinates.ProjectiveModel.TorusTest
#print ZilberPink.Coordinates.AffineLoopRealization
#check ZilberPink.Coordinates.zilberPink_of_jets
#print axioms ZilberPink.Coordinates.zilberPink_of_jets
#check ZilberPink.Coordinates.zilberPink_iff_atypicalLocus
#print axioms ZilberPink.Coordinates.zilberPink_iff_atypicalLocus
#check ZilberPink.Coordinates.Variation.zilberPink_small_or_full
#print axioms ZilberPink.Coordinates.Variation.zilberPink_small_or_full
#check ZilberPink.Coordinates.Variation.atypicalByDimension_eq
#print axioms ZilberPink.Coordinates.Variation.atypicalByDimension_eq
#check ZilberPink.Coordinates.Variation.geometricDefect_iff
#print axioms ZilberPink.Coordinates.Variation.geometricDefect_iff
#check ZilberPink.Coordinates.Variation.subperiod_dimension
#print axioms ZilberPink.Coordinates.Variation.subperiod_dimension
#check ZilberPink.Coordinates.Variation.dense_subperiod_regular
#print axioms ZilberPink.Coordinates.Variation.dense_subperiod_regular
#check ZilberPink.Coordinates.Variation.analytic_subperiod
#print axioms ZilberPink.Coordinates.Variation.analytic_subperiod
#check ZilberPink.Coordinates.Variation.embedded_subperiod
#print axioms ZilberPink.Coordinates.Variation.embedded_subperiod
#check ZilberPink.Coordinates.Variation.isClosed_hodgeSingular_preimage
#print axioms ZilberPink.Coordinates.Variation.isClosed_hodgeSingular_preimage
#check ZilberPink.Coordinates.Variation.singular_preimage_proper
#print axioms ZilberPink.Coordinates.Variation.singular_preimage_proper
#check ZilberPink.Coordinates.Variation.domainGeometry
#print axioms ZilberPink.Coordinates.Variation.domainGeometry
#check ZilberPink.Coordinates.Variation.chosen_of_finiteOptima
#print axioms ZilberPink.Coordinates.Variation.chosen_of_finiteOptima
#check ZilberPink.Coordinates.Variation.domainConclusion_full
#print axioms ZilberPink.Coordinates.Variation.domainConclusion_full
#check ZilberPink.Coordinates.Variation.finiteUnion_full
#print axioms ZilberPink.Coordinates.Variation.finiteUnion_full
#check ZilberPink.Coordinates.singularPreimages
#print axioms ZilberPink.Coordinates.singularPreimages
#check ZilberPink.Coordinates.domainFiniteness_of_optima
#print axioms ZilberPink.Coordinates.domainFiniteness_of_optima
#check ZilberPink.Coordinates.domainFiniteness_of_jets
#print axioms ZilberPink.Coordinates.domainFiniteness_of_jets
#check ZilberPink.Coordinates.arithmeticFiniteness_of_jets
#print axioms ZilberPink.Coordinates.arithmeticFiniteness_of_jets
#check ZilberPink.Coordinates.atypicalLocus_of_jets
#print axioms ZilberPink.Coordinates.atypicalLocus_of_jets
#check ZilberPink.Coordinates.atypicalLocus_of_sectors
#print axioms ZilberPink.Coordinates.atypicalLocus_of_sectors
#check ZilberPink.Coordinates.ArcResolution.resolves
#print axioms ZilberPink.Coordinates.ArcResolution.resolves
#check ZilberPink.Coordinates.Variation.isClosed_classCount
#print axioms ZilberPink.Coordinates.Variation.isClosed_classCount
#check ZilberPink.Coordinates.Variation.hasBoundedComponents
#print axioms ZilberPink.Coordinates.Variation.hasBoundedComponents
#check ZilberPink.Coordinates.Variation.closedTransported
#print axioms ZilberPink.Coordinates.Variation.closedTransported
#check ZilberPink.Coordinates.Variation.closedTensorOrbits
#print axioms ZilberPink.Coordinates.Variation.closedTensorOrbits
#check ZilberPink.Coordinates.ProjectiveModel.hasBoundaryAtlas
#print axioms ZilberPink.Coordinates.ProjectiveModel.hasBoundaryAtlas
#check ZilberPink.Coordinates.Variation.badPair_of_irregular
#print axioms ZilberPink.Coordinates.Variation.badPair_of_irregular
#check ZilberPink.Coordinates.Variation.exists_period_wall
#print axioms ZilberPink.Coordinates.Variation.exists_period_wall
#check ZilberPink.Coordinates.JointCusp.Pencils.zerosAt_pair
#print axioms ZilberPink.Coordinates.JointCusp.Pencils.zerosAt_pair
#check ZilberPink.Coordinates.Variation.period_face_agreement
#print axioms ZilberPink.Coordinates.Variation.period_face_agreement
#check ZilberPink.Coordinates.Variation.isClosed_hodgeSingular_preimage_integral
#print axioms ZilberPink.Coordinates.Variation.isClosed_hodgeSingular_preimage_integral
#check ZilberPink.Coordinates.affineLoopRealization
#print axioms ZilberPink.Coordinates.affineLoopRealization
#check ZilberPink.Coordinates.Variation.exists_free_dominant
#print axioms ZilberPink.Coordinates.Variation.exists_free_dominant
#check ZilberPink.Coordinates.Variation.sector_references
#print axioms ZilberPink.Coordinates.Variation.sector_references
#check ZilberPink.Coordinates.Variation.exists_mark_of_intrinsic_height
#print axioms ZilberPink.Coordinates.Variation.exists_mark_of_intrinsic_height
#check ZilberPink.Coordinates.Variation.optimalHeightBound_iff_marked
#print axioms ZilberPink.Coordinates.Variation.optimalHeightBound_iff_marked
#check ZilberPink.Coordinates.ModelObj.comparedPowers_iff_measured
#print axioms ZilberPink.Coordinates.ModelObj.comparedPowers_iff_measured
#check ZilberPink.Coordinates.DiskMetric.exists_cartan_bound
#print axioms ZilberPink.Coordinates.DiskMetric.exists_cartan_bound
#check ZilberPink.Coordinates.WeilHarmonic.tension_zero
#print axioms ZilberPink.Coordinates.WeilHarmonic.tension_zero
#check ZilberPink.Coordinates.AffineLine.wholeEnergy_mem
#print axioms ZilberPink.Coordinates.AffineLine.wholeEnergy_mem
#check ZilberPink.Coordinates.AffineLine.exists_wholeEnergy_bound
#print axioms ZilberPink.Coordinates.AffineLine.exists_wholeEnergy_bound
#check ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.hasAdjoint_iff_packetPasses
#print axioms ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.hasAdjoint_iff_packetPasses
#check ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.eventually_uniform_packet_test
#print axioms ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.eventually_uniform_packet_test
#check ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.hasAdjoint_of_hodgeReadings
#print axioms ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.hasAdjoint_of_hodgeReadings
#check ZilberPink.Energy.Characters.Plane.finite_nearHodge
#print axioms ZilberPink.Energy.Characters.Plane.finite_nearHodge
#check ZilberPink.Energy.Characters.Equation.eventually_fixed_marked_of_nearHodge
#print axioms ZilberPink.Energy.Characters.Equation.eventually_fixed_marked_of_nearHodge
#check ZilberPink.Trace.ShortWords.trace_eq_mod
#print axioms ZilberPink.Trace.ShortWords.trace_eq_mod
#check ZilberPink.Trace.ShortWords.infinite_orbit_growth
#print axioms ZilberPink.Trace.ShortWords.infinite_orbit_growth
#check ZilberPink.Trace.ShortWords.TraceField.bijective_reading
#print axioms ZilberPink.Trace.ShortWords.TraceField.bijective_reading
#check ZilberPink.CycloSpecialization.irreducible_specialization
#print axioms ZilberPink.CycloSpecialization.irreducible_specialization
#check ZilberPink.CycloSpecialization.irreducible_at_prime
#print axioms ZilberPink.CycloSpecialization.irreducible_at_prime
#check ZilberPink.CycloSpecialization.simultaneous
#print axioms ZilberPink.CycloSpecialization.simultaneous
#check ZilberPink.Precision.LineApprox.LocalPacket.Cluster.Data.simultaneous
#print axioms ZilberPink.Precision.LineApprox.LocalPacket.Cluster.Data.simultaneous
#check ZilberPink.Precision.LineApprox.LocalPacket.Cluster.Curve.exists_returns
#print axioms ZilberPink.Precision.LineApprox.LocalPacket.Cluster.Curve.exists_returns
#check ZilberPink.Coordinates.Variation.isClosed_period_relation
#print axioms ZilberPink.Coordinates.Variation.isClosed_period_relation
#check ZilberPink.Coordinates.Variation.regularOrbit_iff
#print axioms ZilberPink.Coordinates.Variation.regularOrbit_iff
#check ZilberPink.Coordinates.Variation.ArithmeticPatch.Representative.FineData.exists_branch_probes
#print axioms ZilberPink.Coordinates.Variation.ArithmeticPatch.Representative.FineData.exists_branch_probes
#check ZilberPink.Precision.Locus.MaximalSystem.exists_cover_returns
#print axioms ZilberPink.Precision.Locus.MaximalSystem.exists_cover_returns
#print ZilberPink.Coordinates.DominantPresentations
#print ZilberPink.Coordinates.Variation.FreeDominant
#print ZilberPink.Coordinates.Variation.FreeCrossingPullback
#print ZilberPink.Coordinates.PeriodCompanion
#print ZilberPink.Coordinates.ProjectiveModel.FiniteLoopRealization
#print ZilberPink.Coordinates.CuspSymmetry.AnalyticTest
#print ZilberPink.Coordinates.CuspSymmetry.Good
#check ZilberPink.Coordinates.atypicalLocus_of_jets_and_presentations
#print axioms ZilberPink.Coordinates.atypicalLocus_of_jets_and_presentations
#check ZilberPink.Coordinates.atypicalLocus_of_sectors_and_presentations
#print axioms ZilberPink.Coordinates.atypicalLocus_of_sectors_and_presentations
#check ZilberPink.Coordinates.arithmeticFiniteness_of_jets_and_presentations
#print axioms ZilberPink.Coordinates.arithmeticFiniteness_of_jets_and_presentations
#check ZilberPink.Coordinates.DominantPresentations.imageGeometry
#print axioms ZilberPink.Coordinates.DominantPresentations.imageGeometry
#check ZilberPink.Coordinates.DominantPresentations.of_realizations
#print axioms ZilberPink.Coordinates.DominantPresentations.of_realizations
#check ZilberPink.Coordinates.properSingularGeometry
#print axioms ZilberPink.Coordinates.properSingularGeometry
#check ZilberPink.Coordinates.Variation.FreeDominant.geometry
#print axioms ZilberPink.Coordinates.Variation.FreeDominant.geometry
#check ZilberPink.Coordinates.Variation.FreeDominant.conclusion
#print axioms ZilberPink.Coordinates.Variation.FreeDominant.conclusion
#check ZilberPink.Coordinates.Variation.domainGeometry_free
#print axioms ZilberPink.Coordinates.Variation.domainGeometry_free
#check ZilberPink.Coordinates.Variation.thirdKernel_index
#print axioms ZilberPink.Coordinates.Variation.thirdKernel_index
#check ZilberPink.Coordinates.Variation.free_of_thirdKernel
#print axioms ZilberPink.Coordinates.Variation.free_of_thirdKernel
#check ZilberPink.Coordinates.Variation.isClosed_singular_compactLifts
#print axioms ZilberPink.Coordinates.Variation.isClosed_singular_compactLifts
#check ZilberPink.Coordinates.Variation.isClosed_orderThreshold_of_exactCrossing
#print axioms ZilberPink.Coordinates.Variation.isClosed_orderThreshold_of_exactCrossing
#check ZilberPink.Coordinates.ProjectiveModel.full_of_proper_match
#print axioms ZilberPink.Coordinates.ProjectiveModel.full_of_proper_match
#check ZilberPink.Coordinates.CuspSymmetry.bound
#print axioms ZilberPink.Coordinates.CuspSymmetry.bound
#check ZilberPink.Coordinates.CuspSymmetry.finite_tuples
#print axioms ZilberPink.Coordinates.CuspSymmetry.finite_tuples
#check ZilberPink.Coordinates.Tensor.exists_commutation_code
#print axioms ZilberPink.Coordinates.Tensor.exists_commutation_code
#check ZilberPink.Coordinates.Variation.PowerCusp.same_tensor_pencil
#print axioms ZilberPink.Coordinates.Variation.PowerCusp.same_tensor_pencil
#check ZilberPink.Coordinates.Variation.PowerCusp.symmetry_zeros
#print axioms ZilberPink.Coordinates.Variation.PowerCusp.symmetry_zeros
#check ZilberPink.Coordinates.Variation.ArithmeticPatch.Representative.FineData.exists_simultaneous_probes
#print axioms ZilberPink.Coordinates.Variation.ArithmeticPatch.Representative.FineData.exists_simultaneous_probes
#check ZilberPink.Precision.LineApprox.exists_simultaneous_returns
#print axioms ZilberPink.Precision.LineApprox.exists_simultaneous_returns
#check ZilberPink.Precision.LineApprox.rational_equivariant
#print axioms ZilberPink.Precision.LineApprox.rational_equivariant
#check ZilberPink.Precision.LineApprox.exists_simultaneous_returns_over
#print axioms ZilberPink.Precision.LineApprox.exists_simultaneous_returns_over
#check ZilberPink.Precision.LineApprox.fixedAut_relative
#print axioms ZilberPink.Precision.LineApprox.fixedAut_relative
#check ZilberPink.ComplexGerms.LocalBranch.graph_of_frequent
#print axioms ZilberPink.ComplexGerms.LocalBranch.graph_of_frequent
#check ZilberPink.GramVolume.derivative_logdet
#print axioms ZilberPink.GramVolume.derivative_logdet
#check ZilberPink.GramVolume.gradient
#print axioms ZilberPink.GramVolume.gradient
#check ZilberPink.GramVolume.field_variation
#print axioms ZilberPink.GramVolume.field_variation
#check ZilberPink.GramVolume.exists_anchor
#print axioms ZilberPink.GramVolume.exists_anchor
#check ZilberPink.GramVolume.leak_metric
#print axioms ZilberPink.GramVolume.leak_metric
#check ZilberPink.GramVolume.bridge
#print axioms ZilberPink.GramVolume.bridge
#check ZilberPink.GramVolume.positive_of_tests
#print axioms ZilberPink.GramVolume.positive_of_tests
#check ZilberPink.GramVolume.energy_transport
#print axioms ZilberPink.GramVolume.energy_transport
#check ZilberPink.GramVolume.energy_circle
#print axioms ZilberPink.GramVolume.energy_circle
#check ZilberPink.GramVolume.energy_gate
#print axioms ZilberPink.GramVolume.energy_gate
#check ZilberPink.GramVolume.decay
#print axioms ZilberPink.GramVolume.decay
#check ZilberPink.GramVolume.displacement_bound
#print axioms ZilberPink.GramVolume.displacement_bound
#check ZilberPink.GramVolume.displacement_decay
#print axioms ZilberPink.GramVolume.displacement_decay
#check ZilberPink.GramVolume.word_displacement
#print axioms ZilberPink.GramVolume.word_displacement
#check ZilberPink.GramVolume.degree_displacement
#print axioms ZilberPink.GramVolume.degree_displacement
#check ZilberPink.GramVolume.degree_accuracy
#print axioms ZilberPink.GramVolume.degree_accuracy
#check ZilberPink.GramRadius.deficit
#print axioms ZilberPink.GramRadius.deficit
#check ZilberPink.GramRadius.nested
#print axioms ZilberPink.GramRadius.nested
#check ZilberPink.GramRadius.control_of_constant
#print axioms ZilberPink.GramRadius.control_of_constant
#check ZilberPink.GramRadius.control_of_density
#print axioms ZilberPink.GramRadius.control_of_density
#check ZilberPink.GramRadius.word_displacement
#print axioms ZilberPink.GramRadius.word_displacement
#check ZilberPink.GramRadius.sum_bound
#print axioms ZilberPink.GramRadius.sum_bound
#check ZilberPink.GramRadius.fiber_bound
#print axioms ZilberPink.GramRadius.fiber_bound
#check ZilberPink.GramRadius.exists_invariant
#print axioms ZilberPink.GramRadius.exists_invariant
#check ZilberPink.GramRadius.gate_bound
#print axioms ZilberPink.GramRadius.gate_bound
#check ZilberPink.GramRadius.conjugate_gate
#print axioms ZilberPink.GramRadius.conjugate_gate
#check ZilberPink.GramRadius.short_gate
#print axioms ZilberPink.GramRadius.short_gate
#check ZilberPink.GramRadius.mixed_gate
#print axioms ZilberPink.GramRadius.mixed_gate
#check ZilberPink.GramRadius.transport_bound
#print axioms ZilberPink.GramRadius.transport_bound
#check ZilberPink.GramRadius.boundary_gate
#print axioms ZilberPink.GramRadius.boundary_gate
#check ZilberPink.GramRadius.boundary_transport
#print axioms ZilberPink.GramRadius.boundary_transport
#check ZilberPink.GramRadius.ordinary_limit
#print axioms ZilberPink.GramRadius.ordinary_limit
#check ZilberPink.GramRadius.gate_decay
#print axioms ZilberPink.GramRadius.gate_decay
#print ZilberPink.Coordinates.HigherImageGeometry
#print ZilberPink.Coordinates.Variation.ResidualImageGeometry
#print ZilberPink.Coordinates.ProjectiveModel.HasExactCrossingCover
#print ZilberPink.Coordinates.CrossingPresentations
#print ZilberPink.Coordinates.SingularPreimages
#print ZilberPink.Coordinates.Variation.FreePullback
#print ZilberPink.Coordinates.ProperSingularGeometry
#print ZilberPink.Coordinates.PeriodSymmetry.Marked
#print ZilberPink.Coordinates.JointCusp.RayDegree.Tests
#print ZilberPink.Coordinates.JointCusp.RayDegree.Bound
#print ZilberPink.Coordinates.JointCusp.RayDegree.Polynomial
#check ZilberPink.Coordinates.Variation.boundedComponents_of_exact
#print axioms ZilberPink.Coordinates.Variation.boundedComponents_of_exact
#check ZilberPink.Coordinates.Variation.closedTensorOrbits_of_exact
#print axioms ZilberPink.Coordinates.Variation.closedTensorOrbits_of_exact
#check ZilberPink.Coordinates.Variation.closedTransported_of_exact
#print axioms ZilberPink.Coordinates.Variation.closedTransported_of_exact
#check ZilberPink.Coordinates.Variation.domainConclusion_exact_full
#print axioms ZilberPink.Coordinates.Variation.domainConclusion_exact_full
#check ZilberPink.Coordinates.Variation.domainGeometry_iff_exact
#print axioms ZilberPink.Coordinates.Variation.domainGeometry_iff_exact
#check ZilberPink.Coordinates.Variation.domainGeometry_iff_residualImage
#print axioms ZilberPink.Coordinates.Variation.domainGeometry_iff_residualImage
#check ZilberPink.Coordinates.Variation.numerical_exact_of_jets
#print axioms ZilberPink.Coordinates.Variation.numerical_exact_of_jets
#check ZilberPink.Coordinates.Variation.exact_of_jets
#print axioms ZilberPink.Coordinates.Variation.exact_of_jets
#check ZilberPink.Coordinates.atypicalLocus_of_jets_and_image_geometry
#print axioms ZilberPink.Coordinates.atypicalLocus_of_jets_and_image_geometry
#check ZilberPink.Coordinates.atypicalLocus_of_sectors_and_image_geometry
#print axioms ZilberPink.Coordinates.atypicalLocus_of_sectors_and_image_geometry
#check ZilberPink.Coordinates.atypicalLocus_of_jets_crossings_and_singular
#print axioms ZilberPink.Coordinates.atypicalLocus_of_jets_crossings_and_singular
#check ZilberPink.Coordinates.PeriodSymmetry.isClosed_equal
#print axioms ZilberPink.Coordinates.PeriodSymmetry.isClosed_equal
#check ZilberPink.Coordinates.Variation.isClosed_equalPeriod
#print axioms ZilberPink.Coordinates.Variation.isClosed_equalPeriod
#check ZilberPink.Coordinates.ProjectiveModel.HasExactCrossingCover.segre
#print axioms ZilberPink.Coordinates.ProjectiveModel.HasExactCrossingCover.segre
#check ZilberPink.Coordinates.Variation.domainGeometry_of_free_extension
#print axioms ZilberPink.Coordinates.Variation.domainGeometry_of_free_extension
#check ZilberPink.Coordinates.Variation.domainGeometry_of_freePullback
#print axioms ZilberPink.Coordinates.Variation.domainGeometry_of_freePullback
#check ZilberPink.Coordinates.Variation.PowerCusp.bounded
#print axioms ZilberPink.Coordinates.Variation.PowerCusp.bounded
#check ZilberPink.Coordinates.UniformClass.linear_of_square
#print axioms ZilberPink.Coordinates.UniformClass.linear_of_square
#check ZilberPink.Coordinates.UniformClass.bound
#print axioms ZilberPink.Coordinates.UniformClass.bound
#check ZilberPink.Coordinates.WeightEstimate.Chains.Reflected.local_all
#print axioms ZilberPink.Coordinates.WeightEstimate.Chains.Reflected.local_all
#check ZilberPink.Coordinates.JointCusp.Pencils.face_dims
#print axioms ZilberPink.Coordinates.JointCusp.Pencils.face_dims
#check ZilberPink.Coordinates.JointCusp.Pencils.exists_pick
#print axioms ZilberPink.Coordinates.JointCusp.Pencils.exists_pick
#check ZilberPink.Coordinates.JointCusp.Pencils.corner_upper
#print axioms ZilberPink.Coordinates.JointCusp.Pencils.corner_upper
#check ZilberPink.Coordinates.JointCusp.Pencils.corner_lower
#print axioms ZilberPink.Coordinates.JointCusp.Pencils.corner_lower
#check ZilberPink.Coordinates.JointCusp.grading_offsets
#print axioms ZilberPink.Coordinates.JointCusp.grading_offsets
#check ZilberPink.Coordinates.JointCusp.Pencils.finite_strip
#print axioms ZilberPink.Coordinates.JointCusp.Pencils.finite_strip
#check ZilberPink.Coordinates.JointCusp.Pencils.finite_corner
#print axioms ZilberPink.Coordinates.JointCusp.Pencils.finite_corner
#check ZilberPink.Coordinates.JointCusp.Pencils.boundedOffsets
#print axioms ZilberPink.Coordinates.JointCusp.Pencils.boundedOffsets
#check ZilberPink.Coordinates.JointCusp.RayDegree.Tests.bound
#print axioms ZilberPink.Coordinates.JointCusp.RayDegree.Tests.bound
#check ZilberPink.Coordinates.JointCusp.Pencils.strip_operators
#print axioms ZilberPink.Coordinates.JointCusp.Pencils.strip_operators
#check ZilberPink.Coordinates.JointCusp.Pencils.uniform_operators
#print axioms ZilberPink.Coordinates.JointCusp.Pencils.uniform_operators
#check ZilberPink.Coordinates.JointCusp.StepFrame.tower_mixed
#print axioms ZilberPink.Coordinates.JointCusp.StepFrame.tower_mixed
#check ZilberPink.Coordinates.JointCusp.StepFrame.uniform_transfer
#print axioms ZilberPink.Coordinates.JointCusp.StepFrame.uniform_transfer
#check ZilberPink.Coordinates.JointCusp.StepFrame.numerator_eq
#print axioms ZilberPink.Coordinates.JointCusp.StepFrame.numerator_eq
#check ZilberPink.Coordinates.JointCusp.StepFrame.poly_numerator
#print axioms ZilberPink.Coordinates.JointCusp.StepFrame.poly_numerator
#check ZilberPink.Coordinates.JointCusp.StepFrame.complementary
#print axioms ZilberPink.Coordinates.JointCusp.StepFrame.complementary
#check ZilberPink.MixedFiltrations.Morphism.jump_shift
#print axioms ZilberPink.MixedFiltrations.Morphism.jump_shift
#check ZilberPink.Precision.HeightLE.of_root
#print axioms ZilberPink.Precision.HeightLE.of_root
#check ZilberPink.Precision.fineBits_accuracy
#print axioms ZilberPink.Precision.fineBits_accuracy
#check ZilberPink.Precision.fineBits_cost
#print axioms ZilberPink.Precision.fineBits_cost
#check ZilberPink.Precision.Locus.MaximalSystem.independent_fine_sheets
#print axioms ZilberPink.Precision.Locus.MaximalSystem.independent_fine_sheets
#check ZilberPink.Precision.LineApprox.absoluteHeight_map
#print axioms ZilberPink.Precision.LineApprox.absoluteHeight_map
#check ZilberPink.Precision.LineApprox.absoluteHeight_le_mahler
#print axioms ZilberPink.Precision.LineApprox.absoluteHeight_le_mahler
#check ZilberPink.Precision.LineApprox.exists_root_of_tests
#print axioms ZilberPink.Precision.LineApprox.exists_root_of_tests
#check ZilberPink.Precision.LineApprox.exists_strict_point
#print axioms ZilberPink.Precision.LineApprox.exists_strict_point
#check ZilberPink.Precision.Locus.MaximalSystem.exists_strict_return
#print axioms ZilberPink.Precision.Locus.MaximalSystem.exists_strict_return
#check ZilberPink.Coordinates.Variation.ArithmeticPatch.Representative.FineData.exists_strict_probes
#print axioms ZilberPink.Coordinates.Variation.ArithmeticPatch.Representative.FineData.exists_strict_probes
#check ZilberPink.Coordinates.Variation.ArithmeticPatch.Representative.FineData.exists_dyadic_probes
#print axioms ZilberPink.Coordinates.Variation.ArithmeticPatch.Representative.FineData.exists_dyadic_probes
#check ZilberPink.Coordinates.WeightEstimate.Chains.LimitFiltration.comparison_commute
#print axioms ZilberPink.Coordinates.WeightEstimate.Chains.LimitFiltration.comparison_commute
#check ZilberPink.Coordinates.WeilBand.Graded.mask
#print axioms ZilberPink.Coordinates.WeilBand.Graded.mask
#check ZilberPink.Coordinates.WeilBand.exists_ray
#print axioms ZilberPink.Coordinates.WeilBand.exists_ray
#check ZilberPink.Coordinates.JointCusp.Pencils.face_limit_weighted
#print axioms ZilberPink.Coordinates.JointCusp.Pencils.face_limit_weighted
#check ZilberPink.Coordinates.JointCusp.Pencils.weighted_level
#print axioms ZilberPink.Coordinates.JointCusp.Pencils.weighted_level
#check ZilberPink.FrameConjugate.exists_model
#print axioms ZilberPink.FrameConjugate.exists_model
#check ZilberPink.RiemannCover.Model.Conjugate.pathConnected
#print axioms ZilberPink.RiemannCover.Model.Conjugate.pathConnected
#check ZilberPink.FrameConjugate.frame
#print axioms ZilberPink.FrameConjugate.frame
#check ZilberPink.FrameConjugate.coeff_regular
#print axioms ZilberPink.FrameConjugate.coeff_regular
#check ZilberPink.FrameConjugate.cauchyTransport
#print axioms ZilberPink.FrameConjugate.cauchyTransport
#check ZilberPink.FrameConjugate.gates
#print axioms ZilberPink.FrameConjugate.gates
#check ZilberPink.FrameConjugate.all_places
#print axioms ZilberPink.FrameConjugate.all_places
#check ZilberPink.GramLeak.leak_gram
#print axioms ZilberPink.GramLeak.leak_gram
#check ZilberPink.GramLeak.logVol_mul
#print axioms ZilberPink.GramLeak.logVol_mul
#check ZilberPink.GramLeak.circle_read
#print axioms ZilberPink.GramLeak.circle_read
#check ZilberPink.GramLeak.principal_read
#print axioms ZilberPink.GramLeak.principal_read
#check ZilberPink.GramLeak.circle_growth
#print axioms ZilberPink.GramLeak.circle_growth
#check ZilberPink.GramLeak.calibration
#print axioms ZilberPink.GramLeak.calibration
#check ZilberPink.GramLeak.raw_units
#print axioms ZilberPink.GramLeak.raw_units
#check ZilberPink.GramLeak.gate_stability
#print axioms ZilberPink.GramLeak.gate_stability
#check ZilberPink.GramLeak.scale_limit
#print axioms ZilberPink.GramLeak.scale_limit
#check ZilberPink.GramLeak.vanishing
#print axioms ZilberPink.GramLeak.vanishing
#check ZilberPink.GramLeak.parallel_gate
#print axioms ZilberPink.GramLeak.parallel_gate
#check ZilberPink.GramLeak.uniform_transport
#print axioms ZilberPink.GramLeak.uniform_transport
#check ZilberPink.GramLeak.tails_bound
#print axioms ZilberPink.GramLeak.tails_bound
#check ZilberPink.GramLeak.invariance_bound
#print axioms ZilberPink.GramLeak.invariance_bound
#check ZilberPink.GramField.metric_variation
#print axioms ZilberPink.GramField.metric_variation
#check ZilberPink.GramField.orbit_bound
#print axioms ZilberPink.GramField.orbit_bound
#check ZilberPink.GramField.energy_transport
#print axioms ZilberPink.GramField.energy_transport
#check ZilberPink.GramField.energy_gate
#print axioms ZilberPink.GramField.energy_gate
#print ZilberPink.Coordinates.CurveAndHigherSectorMeasurements
#print ZilberPink.Coordinates.HigherResidualGeometry
#print ZilberPink.Coordinates.Variation.ResidualBoundaryGeometry
#print ZilberPink.Coordinates.Variation.SectorJetData
#print ZilberPink.Transport.RelativeLaws
#print ZilberPink.Transport.Volume.Action
#print ZilberPink.Transport.Volume.GatePair
#print ZilberPink.Transport.Volume.SmallDifference
#print ZilberPink.Entropy.ReadingPlanes
#print ZilberPink.Entropy.ReadingPlanes.Refinements
#check ZilberPink.Coordinates.atypicalLocus_of_sectors_and_residual_geometry
#print axioms ZilberPink.Coordinates.atypicalLocus_of_sectors_and_residual_geometry
#check ZilberPink.Coordinates.arithmeticFiniteness_of_jets_and_residual_geometry
#print axioms ZilberPink.Coordinates.arithmeticFiniteness_of_jets_and_residual_geometry
#check ZilberPink.Coordinates.higherGeometry_iff_residual
#print axioms ZilberPink.Coordinates.higherGeometry_iff_residual
#check ZilberPink.Transport.RelativeLaws.unique_extension
#print axioms ZilberPink.Transport.RelativeLaws.unique_extension
#check ZilberPink.Transport.Volume.completed_laws
#print axioms ZilberPink.Transport.Volume.completed_laws
#check ZilberPink.Transport.MetricFamily.complete_swap
#print axioms ZilberPink.Transport.MetricFamily.complete_swap
#check ZilberPink.Transport.Volume.band_approx
#print axioms ZilberPink.Transport.Volume.band_approx
#check ZilberPink.Transport.Volume.smallDifference_gatePair
#print axioms ZilberPink.Transport.Volume.smallDifference_gatePair
#check ZilberPink.Transport.Volume.ideal_le_actual
#print axioms ZilberPink.Transport.Volume.ideal_le_actual
#check ZilberPink.Trace.Rectangle.HasMidpoints.log_converges
#print axioms ZilberPink.Trace.Rectangle.HasMidpoints.log_converges
#check ZilberPink.Trace.Rectangle.HasMidpoints.Plane.log_square
#print axioms ZilberPink.Trace.Rectangle.HasMidpoints.Plane.log_square
#check ZilberPink.Entropy.ReadingPlanes.perturbed_lower
#print axioms ZilberPink.Entropy.ReadingPlanes.perturbed_lower
#check ZilberPink.Entropy.ReadingPlanes.Refinements.upper
#print axioms ZilberPink.Entropy.ReadingPlanes.Refinements.upper
#check ZilberPink.FrameTaylor.eisenstein_of_simple_root
#print axioms ZilberPink.FrameTaylor.eisenstein_of_simple_root
#check ZilberPink.ArithmeticFrame.Regular.eisenstein
#print axioms ZilberPink.ArithmeticFrame.Regular.eisenstein
#check ZilberPink.ArithmeticFrame.uniform_taylor
#print axioms ZilberPink.ArithmeticFrame.uniform_taylor
#check ZilberPink.ArithmeticFrame.Frame.cauchyTransport_apply
#print axioms ZilberPink.ArithmeticFrame.Frame.cauchyTransport_apply
#check ZilberPink.ArithmeticFrame.Frame.transport_denominator
#print axioms ZilberPink.ArithmeticFrame.Frame.transport_denominator
#check ZilberPink.ArithmeticFrame.Frame.transport_finite_places
#print axioms ZilberPink.ArithmeticFrame.Frame.transport_finite_places
#check ZilberPink.ArithmeticFrame.uniform_short_paths
#print axioms ZilberPink.ArithmeticFrame.uniform_short_paths
#check ZilberPink.ArithmeticFrame.Frame.short_transport
#print axioms ZilberPink.ArithmeticFrame.Frame.short_transport
#check ZilberPink.ArithmeticFrame.Frame.prescribed_principal_part
#print axioms ZilberPink.ArithmeticFrame.Frame.prescribed_principal_part
#check ZilberPink.ArithmeticFrame.Frame.cauchyTransport_numerator
#print axioms ZilberPink.ArithmeticFrame.Frame.cauchyTransport_numerator
#check ZilberPink.ArithmeticFrame.Frame.transport_relabel
#print axioms ZilberPink.ArithmeticFrame.Frame.transport_relabel
#check ZilberPink.ArithmeticFrame.Frame.transport_restrict
#print axioms ZilberPink.ArithmeticFrame.Frame.transport_restrict
#check ZilberPink.ArithmeticFrame.Frame.transport_fixed
#print axioms ZilberPink.ArithmeticFrame.Frame.transport_fixed
#check ZilberPink.CauchyGate.det_gate
#print axioms ZilberPink.CauchyGate.det_gate
#check ZilberPink.CauchyGate.inv_gate
#print axioms ZilberPink.CauchyGate.inv_gate
#check ZilberPink.CauchyGate.uniform_products
#print axioms ZilberPink.CauchyGate.uniform_products
#check ZilberPink.CauchyGate.uniform_gates
#print axioms ZilberPink.CauchyGate.uniform_gates
#check ZilberPink.CauchyGate.ideal_eq_perm
#print axioms ZilberPink.CauchyGate.ideal_eq_perm
#check ZilberPink.CauchyGate.convergent_gates
#print axioms ZilberPink.CauchyGate.convergent_gates
#check ZilberPink.CauchyGate.uniform_log_growth
#print axioms ZilberPink.CauchyGate.uniform_log_growth
#check ZilberPink.CauchyGate.gate_denominator
#print axioms ZilberPink.CauchyGate.gate_denominator
#check ZilberPink.MixedFiltrations.front_eq
#print axioms ZilberPink.MixedFiltrations.front_eq
#check ZilberPink.MixedFiltrations.independent
#print axioms ZilberPink.MixedFiltrations.independent
#check ZilberPink.MixedFiltrations.Morphism.map_front
#print axioms ZilberPink.MixedFiltrations.Morphism.map_front
#check ZilberPink.MixedFiltrations.Morphism.cut_level
#print axioms ZilberPink.MixedFiltrations.Morphism.cut_level
#check ZilberPink.Coordinates.WeightEstimate.Chains.LimitFiltration.mixed
#print axioms ZilberPink.Coordinates.WeightEstimate.Chains.LimitFiltration.mixed
#check ZilberPink.Coordinates.JointCusp.Pencils.exists_faceSystem
#print axioms ZilberPink.Coordinates.JointCusp.Pencils.exists_faceSystem
#check ZilberPink.Coordinates.JointCusp.FaceSystem.real_strings
#print axioms ZilberPink.Coordinates.JointCusp.FaceSystem.real_strings
#check ZilberPink.Coordinates.JointCusp.FaceSystem.exists_integral_adapted
#print axioms ZilberPink.Coordinates.JointCusp.FaceSystem.exists_integral_adapted
#check ZilberPink.Coordinates.JointCusp.Pencils.tower_upper
#print axioms ZilberPink.Coordinates.JointCusp.Pencils.tower_upper
#check ZilberPink.Coordinates.JointCusp.Pencils.tower_norm
#print axioms ZilberPink.Coordinates.JointCusp.Pencils.tower_norm
#check ZilberPink.Coordinates.JointCusp.Pencils.strip_norm
#print axioms ZilberPink.Coordinates.JointCusp.Pencils.strip_norm
#check ZilberPink.Coordinates.rank_le_of_lowering
#print axioms ZilberPink.Coordinates.rank_le_of_lowering
#check ZilberPink.Coordinates.Variation.SectorJetData.comparison_rank
#print axioms ZilberPink.Coordinates.Variation.SectorJetData.comparison_rank
#check ZilberPink.Coordinates.Variation.SectorJetData.measuredJets_of_sectorBands
#print axioms ZilberPink.Coordinates.Variation.SectorJetData.measuredJets_of_sectorBands
#check ZilberPink.Coordinates.ModelObj.finite_descent_of_sector_measurements
#print axioms ZilberPink.Coordinates.ModelObj.finite_descent_of_sector_measurements
#check ZilberPink.Coordinates.atypicalLocus_of_sector_measurements
#print axioms ZilberPink.Coordinates.atypicalLocus_of_sector_measurements
#print ZilberPink.Coordinates.CurveAndHigherJetTests
#print ZilberPink.Coordinates.CurveAndHigherScaledMeasurements
#print ZilberPink.Coordinates.ModelObj.ScaledMeasurementPowers
#print ZilberPink.Coordinates.Variation.CommonBoundaryCover
#print ZilberPink.Coordinates.JointCusp.BoundedOffsets
#print ZilberPink.Entropy.UniformSplit
#print ZilberPink.Entropy.DigitReadings
#print ZilberPink.Trace.DigitMeasurement
#print ZilberPink.Transport.Volume
#print ZilberPink.Transport.Volume.F
#print ZilberPink.Transport.Volume.U
#print ZilberPink.Transport.Volume.E
#print ZilberPink.Transport.Volume.law
#print ZilberPink.Transport.MetricFamily
#print ZilberPink.Transport.MetricFamily.Point
#print ZilberPink.Trace.Rectangle.penalty
#print ZilberPink.Trace.Rectangle.DoubleTest
#print ZilberPink.Trace.Rectangle.WeightedTest
#print ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.WordFrame
#print ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.WordFrame.GoodWidth
#print ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.WordFrame.DigitTransport
#check ZilberPink.Coordinates.Variation.CommonBoundaryCover.tensor
#print axioms ZilberPink.Coordinates.Variation.CommonBoundaryCover.tensor
#check ZilberPink.Coordinates.JointCusp.Pencils.commonWeights_iff
#print axioms ZilberPink.Coordinates.JointCusp.Pencils.commonWeights_iff
#check ZilberPink.Coordinates.Variation.closedTensorOrbits_of_commonBoundary_cover
#print axioms ZilberPink.Coordinates.Variation.closedTensorOrbits_of_commonBoundary_cover
#check ZilberPink.Coordinates.Variation.closedTransported_of_commonBoundary_cover
#print axioms ZilberPink.Coordinates.Variation.closedTransported_of_commonBoundary_cover
#check ZilberPink.Coordinates.Variation.domainConclusion_commonBoundary_full
#print axioms ZilberPink.Coordinates.Variation.domainConclusion_commonBoundary_full
#check ZilberPink.Coordinates.Variation.domainGeometry_commonBoundary_full
#print axioms ZilberPink.Coordinates.Variation.domainGeometry_commonBoundary_full
#check ZilberPink.Coordinates.Variation.domainGeometry_iff_commonBoundary_cover
#print axioms ZilberPink.Coordinates.Variation.domainGeometry_iff_commonBoundary_cover
#check ZilberPink.Coordinates.JointCusp.Pencils.boundedOffsets_of_common
#print axioms ZilberPink.Coordinates.JointCusp.Pencils.boundedOffsets_of_common
#check ZilberPink.Entropy.UniformSplit.mass_joint
#print axioms ZilberPink.Entropy.UniformSplit.mass_joint
#check ZilberPink.Entropy.UniformSplit.entropy
#print axioms ZilberPink.Entropy.UniformSplit.entropy
#check ZilberPink.Entropy.gate_digit_split
#print axioms ZilberPink.Entropy.gate_digit_split
#check ZilberPink.Entropy.shear_split
#print axioms ZilberPink.Entropy.shear_split
#check ZilberPink.Entropy.upper_scalar
#print axioms ZilberPink.Entropy.upper_scalar
#check ZilberPink.Entropy.shear_ambiguity
#print axioms ZilberPink.Entropy.shear_ambiguity
#check ZilberPink.Entropy.DigitReadings.lower
#print axioms ZilberPink.Entropy.DigitReadings.lower
#check ZilberPink.Entropy.DigitReadings.corrected_lower
#print axioms ZilberPink.Entropy.DigitReadings.corrected_lower
#check ZilberPink.Entropy.DigitReadings.linear_lower
#print axioms ZilberPink.Entropy.DigitReadings.linear_lower
#check ZilberPink.Trace.DigitMeasurement.lower
#print axioms ZilberPink.Trace.DigitMeasurement.lower
#check ZilberPink.Trace.vanishing_ratio_of_readings
#print axioms ZilberPink.Trace.vanishing_ratio_of_readings
#check ZilberPink.Trace.Markings.uniform_mass
#print axioms ZilberPink.Trace.Markings.uniform_mass
#check ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.exists_wordFrame
#print axioms ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.exists_wordFrame
#check ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.WordFrame.cover
#print axioms ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.WordFrame.cover
#check ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.WordFrame.packets_small
#print axioms ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.WordFrame.packets_small
#check ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.WordFrame.exists_goodWidth
#print axioms ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.WordFrame.exists_goodWidth
#check ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.WordFrame.finite_of_transport
#print axioms ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.WordFrame.finite_of_transport
#check ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.adjoint_of_digit_transport
#print axioms ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.adjoint_of_digit_transport
#check ZilberPink.Trace.Rectangle.DoubleTest.weight
#print axioms ZilberPink.Trace.Rectangle.DoubleTest.weight
#check ZilberPink.Trace.Rectangle.WeightedTest.exists_midpoint
#print axioms ZilberPink.Trace.Rectangle.WeightedTest.exists_midpoint
#check ZilberPink.Trace.Rectangle.hasMidpoints_of_doubleTest
#print axioms ZilberPink.Trace.Rectangle.hasMidpoints_of_doubleTest
#check ZilberPink.Transport.Volume.F_triangle
#print axioms ZilberPink.Transport.Volume.F_triangle
#check ZilberPink.Transport.Volume.E_submod
#print axioms ZilberPink.Transport.Volume.E_submod
#check ZilberPink.Transport.Volume.E_shift
#print axioms ZilberPink.Transport.Volume.E_shift
#check ZilberPink.Transport.Volume.dist_sq
#print axioms ZilberPink.Transport.Volume.dist_sq
#check ZilberPink.Transport.Volume.grid_meet
#print axioms ZilberPink.Transport.Volume.grid_meet
#check ZilberPink.Transport.Volume.grid_step
#print axioms ZilberPink.Transport.Volume.grid_step
#check ZilberPink.Transport.Volume.grid_estimate
#print axioms ZilberPink.Transport.Volume.grid_estimate
#check ZilberPink.Transport.Volume.doubleTest
#print axioms ZilberPink.Transport.Volume.doubleTest
#check ZilberPink.Transport.Volume.hasMidpoints
#print axioms ZilberPink.Transport.Volume.hasMidpoints
#check ZilberPink.Transport.Volume.completion
#print axioms ZilberPink.Transport.Volume.completion
#check ZilberPink.Transport.Volume.measure_upper
#print axioms ZilberPink.Transport.Volume.measure_upper
#check ZilberPink.Transport.Volume.ae_bounded
#print axioms ZilberPink.Transport.Volume.ae_bounded
#check ZilberPink.Transport.Volume.test
#print axioms ZilberPink.Transport.Volume.test
#check ZilberPink.Transport.Volume.reverse
#print axioms ZilberPink.Transport.Volume.reverse
#check ZilberPink.Transport.Volume.mean
#print axioms ZilberPink.Transport.Volume.mean
#check ZilberPink.Transport.Volume.second
#print axioms ZilberPink.Transport.Volume.second
#check ZilberPink.Transport.Volume.eq_law
#print axioms ZilberPink.Transport.Volume.eq_law
#check ZilberPink.Transport.Volume.through_left
#print axioms ZilberPink.Transport.Volume.through_left
#check ZilberPink.Transport.Volume.through_right
#print axioms ZilberPink.Transport.Volume.through_right
#check ZilberPink.Transport.Law.SplitTest.norm_le
#print axioms ZilberPink.Transport.Law.SplitTest.norm_le
#check ZilberPink.Transport.Law.SplitTest.tail
#print axioms ZilberPink.Transport.Law.SplitTest.tail
#check ZilberPink.Transport.Law.smallTails_of_split
#print axioms ZilberPink.Transport.Law.smallTails_of_split
#check ZilberPink.Transport.Law.smallTails_of_dominated
#print axioms ZilberPink.Transport.Law.smallTails_of_dominated
#check ZilberPink.Transport.Law.smallTails_of_bounded
#print axioms ZilberPink.Transport.Law.smallTails_of_bounded
#check ZilberPink.Transport.Law.smallTails_of_gaussian
#print axioms ZilberPink.Transport.Law.smallTails_of_gaussian
#check ZilberPink.Transport.Law.ext_test
#print axioms ZilberPink.Transport.Law.ext_test
#check ZilberPink.Transport.MetricFamily.hasMidpoints
#print axioms ZilberPink.Transport.MetricFamily.hasMidpoints
#check ZilberPink.Transport.MetricFamily.hasMidpoints_of_mids
#print axioms ZilberPink.Transport.MetricFamily.hasMidpoints_of_mids
#check ZilberPink.Transport.MetricFamily.isometry_move
#print axioms ZilberPink.Transport.MetricFamily.isometry_move
#check ZilberPink.Transport.MetricFamily.volume_midpoints
#print axioms ZilberPink.Transport.MetricFamily.volume_midpoints
#check ZilberPink.Transport.MetricFamily.volume_swap
#print axioms ZilberPink.Transport.MetricFamily.volume_swap
#check ZilberPink.Coordinates.ModelObj.finite_descent_of_drop_jets
#print axioms ZilberPink.Coordinates.ModelObj.finite_descent_of_drop_jets
#check ZilberPink.Coordinates.ModelObj.arithmetic_finite_iff_drop_estimates
#print axioms ZilberPink.Coordinates.ModelObj.arithmetic_finite_iff_drop_estimates
#check ZilberPink.Coordinates.CurveAndHigherComparisons.jetTests
#print axioms ZilberPink.Coordinates.CurveAndHigherComparisons.jetTests
#check ZilberPink.Coordinates.atypicalLocus_of_drop_jets
#print axioms ZilberPink.Coordinates.atypicalLocus_of_drop_jets
#check ZilberPink.Coordinates.Jets.Probe.twist_mem_of_probe
#print axioms ZilberPink.Coordinates.Jets.Probe.twist_mem_of_probe
#check ZilberPink.Coordinates.Variation.ArithmeticPatch.Representative.dropJetTest_of_auxiliary
#print axioms ZilberPink.Coordinates.Variation.ArithmeticPatch.Representative.dropJetTest_of_auxiliary
#check ZilberPink.Coordinates.Variation.ArithmeticPatch.Representative.dropJetTest_of_measuredTests
#print axioms ZilberPink.Coordinates.Variation.ArithmeticPatch.Representative.dropJetTest_of_measuredTests
#check ZilberPink.Coordinates.Jets.HasMeasuredBands.volume_ge
#print axioms ZilberPink.Coordinates.Jets.HasMeasuredBands.volume_ge
#check ZilberPink.Coordinates.Jets.detector_of_log_volume
#print axioms ZilberPink.Coordinates.Jets.detector_of_log_volume
#check ZilberPink.Coordinates.ModelObj.finite_descent_compact_of_scaled_measurements
#print axioms ZilberPink.Coordinates.ModelObj.finite_descent_compact_of_scaled_measurements
#check ZilberPink.Coordinates.Variation.HasSectorVolumeBand.genericVolume
#print axioms ZilberPink.Coordinates.Variation.HasSectorVolumeBand.genericVolume
#check ZilberPink.Coordinates.atypicalLocus_of_scaled_measurements
#print axioms ZilberPink.Coordinates.atypicalLocus_of_scaled_measurements
#check ZilberPink.ArithmeticFrame.exists_normal_frame
#print axioms ZilberPink.ArithmeticFrame.exists_normal_frame
#check ZilberPink.ArithmeticFrame.Deck.normalized_frame
#print axioms ZilberPink.ArithmeticFrame.Deck.normalized_frame
#check ZilberPink.ArithmeticFrame.Frame.number_field
#print axioms ZilberPink.ArithmeticFrame.Frame.number_field
#check ZilberPink.ArithmeticFrame.Frame.polynomial_bound
#print axioms ZilberPink.ArithmeticFrame.Frame.polynomial_bound
#check ZilberPink.ArithmeticFrame.Frame.bounded_registers
#print axioms ZilberPink.ArithmeticFrame.Frame.bounded_registers
#check ZilberPink.ArithmeticFrame.permute_nonarchimedean
#print axioms ZilberPink.ArithmeticFrame.permute_nonarchimedean
#print ZilberPink.RiemannCover.Model.PointedFixed
#print ZilberPink.RiemannCover.KernelStable
#print ZilberPink.RiemannCover.Realizes
#print ZilberPink.RiemannCover.Model.Defined
#print ZilberPink.RiemannCover.Model.StableKernel
#print ZilberPink.RiemannCover.Model.Tower.Realizes
#print ZilberPink.RiemannCover.Model.loopStabilizer
#print ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.Discrepancy
#print ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.PacketComparison
#print ZilberPink.Trace.Markings.PairSequence
#print ZilberPink.Trace.Markings.PacketField
#print ZilberPink.Trace.Rectangle.Midpoint
#print ZilberPink.Trace.Rectangle.HasMidpoints
#print ZilberPink.Trace.Rectangle.Square
#print ZilberPink.Trace.Rectangle.Reading
#print ZilberPink.Trace.Rectangle.Nested
#print ZilberPink.Trace.Rectangle.Experiment
#print ZilberPink.Transport.Law.SplitTest
#print ZilberPink.Transport.Law.Through
#print ZilberPink.Transport.Law.firstAbove
#print ZilberPink.Transport.Law.secondAbove
#print ZilberPink.Coordinates.Variation.HasPointJetBounds
#print ZilberPink.Coordinates.Variation.ArithmeticPatch.HasWholeJetTest
#print ZilberPink.Coordinates.JointCusp.CommonWeights
#print ZilberPink.Thermal.Matrices.Prices
#check ZilberPink.span_subgroup_fixed
#print axioms ZilberPink.span_subgroup_fixed
#check ZilberPink.RiemannCover.Model.exists_pointed
#print axioms ZilberPink.RiemannCover.Model.exists_pointed
#check ZilberPink.RiemannCover.Model.Label.pos_back
#print axioms ZilberPink.RiemannCover.Model.Label.pos_back
#check ZilberPink.RiemannCover.Model.back_mul
#print axioms ZilberPink.RiemannCover.Model.back_mul
#check ZilberPink.RiemannCover.kernelStable_iff
#print axioms ZilberPink.RiemannCover.kernelStable_iff
#check ZilberPink.RiemannCover.exists_monodromy_over
#print axioms ZilberPink.RiemannCover.exists_monodromy_over
#check ZilberPink.RiemannCover.Realizes.degree
#print axioms ZilberPink.RiemannCover.Realizes.degree
#check ZilberPink.RiemannCover.Model.conjugate_exists
#print axioms ZilberPink.RiemannCover.Model.conjugate_exists
#check ZilberPink.RiemannCover.Model.Conjugate.path
#print axioms ZilberPink.RiemannCover.Model.Conjugate.path
#check ZilberPink.RiemannCover.Model.defined_of_pointed
#print axioms ZilberPink.RiemannCover.Model.defined_of_pointed
#check ZilberPink.RiemannCover.Arrow.defined_joint
#print axioms ZilberPink.RiemannCover.Arrow.defined_joint
#check ZilberPink.RiemannCover.Model.exists_tower_over
#print axioms ZilberPink.RiemannCover.Model.exists_tower_over
#check ZilberPink.RiemannCover.Model.stableKernel_of_tower
#print axioms ZilberPink.RiemannCover.Model.stableKernel_of_tower
#check ZilberPink.RiemannCover.Model.Tower.degree
#print axioms ZilberPink.RiemannCover.Model.Tower.degree
#check ZilberPink.RiemannCover.Model.Tower.label_turn
#print axioms ZilberPink.RiemannCover.Model.Tower.label_turn
#check ZilberPink.RiemannCover.Model.Tower.move_realizes
#print axioms ZilberPink.RiemannCover.Model.Tower.move_realizes
#check ZilberPink.RiemannCover.Model.Tower.conjugate_joint
#print axioms ZilberPink.RiemannCover.Model.Tower.conjugate_joint
#check ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.exists_marked_field
#print axioms ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.exists_marked_field
#check ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.exists_kernel_cover
#print axioms ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.exists_kernel_cover
#check ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.exists_packet_cover_field
#print axioms ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.exists_packet_cover_field
#check ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.packet_cover_embeddings
#print axioms ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.packet_cover_embeddings
#check ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.conjugate_sheet
#print axioms ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.conjugate_sheet
#check ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.conjugate_sheetValue
#print axioms ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.conjugate_sheetValue
#check ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.exists_discrepancy
#print axioms ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.exists_discrepancy
#check ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.Discrepancy.infinite_orbit
#print axioms ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.Discrepancy.infinite_orbit
#check ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.packetComparison_iff
#print axioms ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.packetComparison_iff
#check ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.hasAdjoint_iff_comparison
#print axioms ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.hasAdjoint_iff_comparison
#check ZilberPink.GaloisPacket.field_of_open
#print axioms ZilberPink.GaloisPacket.field_of_open
#check ZilberPink.GaloisPacket.mass_packet
#print axioms ZilberPink.GaloisPacket.mass_packet
#check ZilberPink.Trace.Markings.exists_packet_substitution
#print axioms ZilberPink.Trace.Markings.exists_packet_substitution
#check ZilberPink.Trace.Markings.exists_packetField
#print axioms ZilberPink.Trace.Markings.exists_packetField
#check ZilberPink.Trace.Markings.PacketField.level_iff
#print axioms ZilberPink.Trace.Markings.PacketField.level_iff
#check ZilberPink.Trace.Markings.PacketField.two_packets
#print axioms ZilberPink.Trace.Markings.PacketField.two_packets
#check ZilberPink.Trace.Markings.PacketField.extension
#print axioms ZilberPink.Trace.Markings.PacketField.extension
#check ZilberPink.Trace.fixed_packet_small
#print axioms ZilberPink.Trace.fixed_packet_small
#check ZilberPink.Trace.Markings.log_packets_of_infinite
#print axioms ZilberPink.Trace.Markings.log_packets_of_infinite
#check ZilberPink.Trace.Markings.packets_one_word
#print axioms ZilberPink.Trace.Markings.packets_one_word
#check ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.packets_of_infinite_trace
#print axioms ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.packets_of_infinite_trace
#check ZilberPink.Trace.Rectangle.swap
#print axioms ZilberPink.Trace.Rectangle.swap
#check ZilberPink.Trace.Rectangle.swap_of_laws
#print axioms ZilberPink.Trace.Rectangle.swap_of_laws
#check ZilberPink.Trace.Rectangle.Square.extended
#print axioms ZilberPink.Trace.Rectangle.Square.extended
#check ZilberPink.Trace.Rectangle.Square.read
#print axioms ZilberPink.Trace.Rectangle.Square.read
#check ZilberPink.Trace.Rectangle.Nested.lower
#print axioms ZilberPink.Trace.Rectangle.Nested.lower
#check ZilberPink.Trace.Rectangle.Nested.upper
#print axioms ZilberPink.Trace.Rectangle.Nested.upper
#check ZilberPink.Trace.Rectangle.Experiment.bounds
#print axioms ZilberPink.Trace.Rectangle.Experiment.bounds
#check ZilberPink.Transport.Law.tail_gap
#print axioms ZilberPink.Transport.Law.tail_gap
#check ZilberPink.Transport.Law.truncated_gap
#print axioms ZilberPink.Transport.Law.truncated_gap
#check ZilberPink.Transport.Law.anchored_gap
#print axioms ZilberPink.Transport.Law.anchored_gap
#check ZilberPink.Transport.Law.anchored_limit
#print axioms ZilberPink.Transport.Law.anchored_limit
#check ZilberPink.Transport.Law.second_vanish
#print axioms ZilberPink.Transport.Law.second_vanish
#check ZilberPink.Transport.Law.anchored_eq
#print axioms ZilberPink.Transport.Law.anchored_eq
#check ZilberPink.Trace.Markings.PairSequence.no_bounds
#print axioms ZilberPink.Trace.Markings.PairSequence.no_bounds
#check ZilberPink.Trace.Markings.PairSequence.no_experiment
#print axioms ZilberPink.Trace.Markings.PairSequence.no_experiment
#check ZilberPink.Coordinates.ProjectiveModel.hasBoundaryAtlas_of_curve
#print axioms ZilberPink.Coordinates.ProjectiveModel.hasBoundaryAtlas_of_curve
#check ZilberPink.Coordinates.ModelObj.ordinary_boundaryAtlas_of_curve
#print axioms ZilberPink.Coordinates.ModelObj.ordinary_boundaryAtlas_of_curve
#check ZilberPink.Coordinates.Variation.sector_references_of_atlas
#print axioms ZilberPink.Coordinates.Variation.sector_references_of_atlas
#check ZilberPink.Coordinates.ModelObj.comparedPowers_iff_measured_of_curve
#print axioms ZilberPink.Coordinates.ModelObj.comparedPowers_iff_measured_of_curve
#check ZilberPink.Coordinates.JointCusp.Pencils.finite_positive
#print axioms ZilberPink.Coordinates.JointCusp.Pencils.finite_positive
#check ZilberPink.Coordinates.JointCusp.Pencils.finite_comparable
#print axioms ZilberPink.Coordinates.JointCusp.Pencils.finite_comparable
#check ZilberPink.Coordinates.WeightEstimate.string_transfer
#print axioms ZilberPink.Coordinates.WeightEstimate.string_transfer
#check ZilberPink.Coordinates.Jets.restricted_of_flag
#print axioms ZilberPink.Coordinates.Jets.restricted_of_flag
#check ZilberPink.Coordinates.Variation.ArithmeticPatch.HasJetBounds.wholeJetTest
#print axioms ZilberPink.Coordinates.Variation.ArithmeticPatch.HasJetBounds.wholeJetTest
#check ZilberPink.Coordinates.Variation.ArithmeticPatch.HasWholeJetTest.orbit_drop
#print axioms ZilberPink.Coordinates.Variation.ArithmeticPatch.HasWholeJetTest.orbit_drop
#check ZilberPink.Coordinates.ProjectiveModel.StableOverAlgebraics.defined_of_singletons
#print axioms ZilberPink.Coordinates.ProjectiveModel.StableOverAlgebraics.defined_of_singletons
#check ZilberPink.Coordinates.Variation.HasPointJetBounds.defined_point
#print axioms ZilberPink.Coordinates.Variation.HasPointJetBounds.defined_point
#check ZilberPink.Coordinates.ModelObj.point_jets_iff_finite_defined
#print axioms ZilberPink.Coordinates.ModelObj.point_jets_iff_finite_defined
#check ZilberPink.Coordinates.ModelObj.finiteOptima_compact_curve_of_point_jets
#print axioms ZilberPink.Coordinates.ModelObj.finiteOptima_compact_curve_of_point_jets
#check ZilberPink.Coordinates.ModelObj.domainConclusion_of_point_jets
#print axioms ZilberPink.Coordinates.ModelObj.domainConclusion_of_point_jets
#check ZilberPink.Coordinates.Variation.finiteOptima_of_curve_point_jets
#print axioms ZilberPink.Coordinates.Variation.finiteOptima_of_curve_point_jets
#check ZilberPink.Coordinates.JointCusp.Pencils.finite_common
#print axioms ZilberPink.Coordinates.JointCusp.Pencils.finite_common
#check ZilberPink.Coordinates.JointCusp.Logs.commonWeights_of_proportional
#print axioms ZilberPink.Coordinates.JointCusp.Logs.commonWeights_of_proportional
#check ZilberPink.Thermal.Matrices.Prices.mean_absolute
#print axioms ZilberPink.Thermal.Matrices.Prices.mean_absolute
#check ZilberPink.Thermal.Matrices.Prices.measuredBoxes
#print axioms ZilberPink.Thermal.Matrices.Prices.measuredBoxes
#check ZilberPink.Thermal.Box.matching
#print axioms ZilberPink.Thermal.Box.matching
#check ZilberPink.Thermal.Box.fits_bits
#print axioms ZilberPink.Thermal.Box.fits_bits
#check ZilberPink.Thermal.recover_bit
#print axioms ZilberPink.Thermal.recover_bit
#check ZilberPink.Thermal.insertBit_norm_sq
#print axioms ZilberPink.Thermal.insertBit_norm_sq
#check ZilberPink.Thermal.phase_finite
#print axioms ZilberPink.Thermal.phase_finite
#check ZilberPink.Thermal.translation_invariant
#print axioms ZilberPink.Thermal.translation_invariant
#check ZilberPink.Thermal.Sectors.center_bound
#print axioms ZilberPink.Thermal.Sectors.center_bound
#check ZilberPink.Thermal.Scale.exists_mode
#print axioms ZilberPink.Thermal.Scale.exists_mode
#check ZilberPink.Thermal.Scale.dimensions
#print axioms ZilberPink.Thermal.Scale.dimensions
#check ZilberPink.Thermal.Places.Sampling.conditional_mass
#print axioms ZilberPink.Thermal.Places.Sampling.conditional_mass
#check ZilberPink.Thermal.Places.Sampling.representatives_of_experiment
#print axioms ZilberPink.Thermal.Places.Sampling.representatives_of_experiment
#check ZilberPink.Thermal.Experiment.select_of_growth
#print axioms ZilberPink.Thermal.Experiment.select_of_growth
#print ZilberPink.Coordinates.ProjectiveModel.HasSingleBoundaryCover
#print ZilberPink.Coordinates.Variation.HasLocalGroupDetection
#print ZilberPink.Coordinates.ProjectiveModel.traceKernel
#print ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.galoisGroup
#print ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.FiniteTrace
#print ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.HasAdjoint
#print ZilberPink.RiemannCover.galoisGroup
#check ZilberPink.Coordinates.Variation.domainConclusion_singleBoundary_full
#print axioms ZilberPink.Coordinates.Variation.domainConclusion_singleBoundary_full
#check ZilberPink.Coordinates.Variation.domainGeometry_singleBoundary_full
#print axioms ZilberPink.Coordinates.Variation.domainGeometry_singleBoundary_full
#check ZilberPink.Coordinates.WeightEstimate.Pencils.finite_classes
#print axioms ZilberPink.Coordinates.WeightEstimate.Pencils.finite_classes
#check ZilberPink.Coordinates.HodgeMinors.Relative.EndData.extension
#print axioms ZilberPink.Coordinates.HodgeMinors.Relative.EndData.extension
#check ZilberPink.Coordinates.Variation.zerosAt_wall_count
#print axioms ZilberPink.Coordinates.Variation.zerosAt_wall_count
#check ZilberPink.Coordinates.Variation.analytic_filled_count_of_singleBoundary
#print axioms ZilberPink.Coordinates.Variation.analytic_filled_count_of_singleBoundary
#check ZilberPink.Coordinates.Variation.boundedComponents_of_singleBoundary_cover
#print axioms ZilberPink.Coordinates.Variation.boundedComponents_of_singleBoundary_cover
#check ZilberPink.Coordinates.Variation.closedTensorOrbits_of_singleBoundary_cover
#print axioms ZilberPink.Coordinates.Variation.closedTensorOrbits_of_singleBoundary_cover
#check ZilberPink.Coordinates.Variation.exists_logarithmic_chart
#print axioms ZilberPink.Coordinates.Variation.exists_logarithmic_chart
#check ZilberPink.Coordinates.JointCusp.Pencils.limitFiltration
#print axioms ZilberPink.Coordinates.JointCusp.Pencils.limitFiltration
#check ZilberPink.Coordinates.JointCusp.Pencils.lowers
#print axioms ZilberPink.Coordinates.JointCusp.Pencils.lowers
#check ZilberPink.Coordinates.PadicLie.frameClosure_eq
#print axioms ZilberPink.Coordinates.PadicLie.frameClosure_eq
#check ZilberPink.Coordinates.PadicLie.invariant_iff
#print axioms ZilberPink.Coordinates.PadicLie.invariant_iff
#check ZilberPink.Coordinates.PadicLie.stable_iff_hodge
#print axioms ZilberPink.Coordinates.PadicLie.stable_iff_hodge
#check ZilberPink.Coordinates.Variation.HasHeightComparison.localGroup
#print axioms ZilberPink.Coordinates.Variation.HasHeightComparison.localGroup
#check ZilberPink.Coordinates.Variation.HasLocalGroupDetection.polynomial
#print axioms ZilberPink.Coordinates.Variation.HasLocalGroupDetection.polynomial
#check ZilberPink.Coordinates.arithmeticFiniteness_of_localGroupPowers
#print axioms ZilberPink.Coordinates.arithmeticFiniteness_of_localGroupPowers
#check ZilberPink.Coordinates.PadicLie.stable_of_long_characters
#print axioms ZilberPink.Coordinates.PadicLie.stable_of_long_characters
#check ZilberPink.Coordinates.PadicLie.polynomial_index_and_rows
#print axioms ZilberPink.Coordinates.PadicLie.polynomial_index_and_rows
#check ZilberPink.Coordinates.Variation.hasHeightComparison_iff_marked_height
#print axioms ZilberPink.Coordinates.Variation.hasHeightComparison_iff_marked_height
#check ZilberPink.Coordinates.Variation.hasLocalGroupDetection_iff_compact
#print axioms ZilberPink.Coordinates.Variation.hasLocalGroupDetection_iff_compact
#check ZilberPink.Coordinates.Variation.hasLocalGroupDetection_iff_boundary
#print axioms ZilberPink.Coordinates.Variation.hasLocalGroupDetection_iff_boundary
#check ZilberPink.Coordinates.Variation.hasHeightComparison_of_finite_special
#print axioms ZilberPink.Coordinates.Variation.hasHeightComparison_of_finite_special
#check ZilberPink.Coordinates.ModelObj.comparedPowers_iff_measured_of_compact
#print axioms ZilberPink.Coordinates.ModelObj.comparedPowers_iff_measured_of_compact
#check ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.uniform_trace_field
#print axioms ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.uniform_trace_field
#check ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.completed_galoisAction
#print axioms ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.completed_galoisAction
#check ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.finiteTrace_of_push
#print axioms ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.finiteTrace_of_push
#check ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.hasAdjoint_iff
#print axioms ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.hasAdjoint_iff
#check ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.hasAdjoint_of_push
#print axioms ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.hasAdjoint_of_push
#check ZilberPink.Coordinates.AffineLine.exists_galois_markings
#print axioms ZilberPink.Coordinates.AffineLine.exists_galois_markings
#check ZilberPink.Coordinates.Variation.traceKernel_fixes
#print axioms ZilberPink.Coordinates.Variation.traceKernel_fixes
#check ZilberPink.Coordinates.ProjectiveModel.exists_trace_field
#print axioms ZilberPink.Coordinates.ProjectiveModel.exists_trace_field
#check ZilberPink.Coordinates.CurveAction.topological
#print axioms ZilberPink.Coordinates.CurveAction.topological
#check ZilberPink.Coordinates.CurveAction.finite_conj_iff
#print axioms ZilberPink.Coordinates.CurveAction.finite_conj_iff
#check ZilberPink.RiemannCover.exists_algebraic_curve
#print axioms ZilberPink.RiemannCover.exists_algebraic_curve
#check ZilberPink.RiemannCover.Sheets.exists_conjugates
#print axioms ZilberPink.RiemannCover.Sheets.exists_conjugates
#check ZilberPink.RiemannCover.Sheets.exists_arithmetic_coordinates
#print axioms ZilberPink.RiemannCover.Sheets.exists_arithmetic_coordinates
#check ZilberPink.RiemannCover.regular_equivalence
#print axioms ZilberPink.RiemannCover.regular_equivalence
#check ZilberPink.RiemannCover.exists_arithmetic_model
#print axioms ZilberPink.RiemannCover.exists_arithmetic_model
#check ZilberPink.RiemannCover.separator_bound
#print axioms ZilberPink.RiemannCover.separator_bound
#check ZilberPink.AffineTest.Test.exists_algebraic_path
#print axioms ZilberPink.AffineTest.Test.exists_algebraic_path
#check ZilberPink.RiemannCover.exists_homeomorph_fiber
#print axioms ZilberPink.RiemannCover.exists_homeomorph_fiber
#check ZilberPink.RiemannCover.exists_arithmetic_curve
#print axioms ZilberPink.RiemannCover.exists_arithmetic_curve
#check ZilberPink.RiemannCover.Arrow.arithmetic_graph
#print axioms ZilberPink.RiemannCover.Arrow.arithmetic_graph
#check ZilberPink.RiemannCover.Presentations.realize
#print axioms ZilberPink.RiemannCover.Presentations.realize
#check ZilberPink.RiemannCover.mem_galoisGroup
#print axioms ZilberPink.RiemannCover.mem_galoisGroup
#check ZilberPink.RiemannCover.finiteIndex_galoisGroup
#print axioms ZilberPink.RiemannCover.finiteIndex_galoisGroup
#check ZilberPink.RiemannCover.galoisAction_unique
#print axioms ZilberPink.RiemannCover.galoisAction_unique
#check ZilberPink.RiemannCover.galoisAction_matches
#print axioms ZilberPink.RiemannCover.galoisAction_matches
#check ZilberPink.RiemannCover.continuous_galoisAction
#print axioms ZilberPink.RiemannCover.continuous_galoisAction
#check ZilberPink.Trace.completedMap_injective_of_finiteIndex
#print axioms ZilberPink.Trace.completedMap_injective_of_finiteIndex
#check ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.finiteIndex_galoisGroup
#print axioms ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.finiteIndex_galoisGroup
#check ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.galoisAction_val
#print axioms ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.galoisAction_val
#check ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.continuous_galoisAction
#print axioms ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.continuous_galoisAction
#check ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.mem_galoisGroup_of_conjugate
#print axioms ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.mem_galoisGroup_of_conjugate
#check ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.exists_galois_fixed
#print axioms ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.exists_galois_fixed
#check ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.galoisAction_matches
#print axioms ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic.galoisAction_matches
#print ZilberPink.Coordinates.DominatingComparisons
#print ZilberPink.Coordinates.Variation.FiniteMonodromyAt
#print ZilberPink.Coordinates.AffineLine.ArithmeticChart
#print ZilberPink.Energy.Characters.Equation.System.ClosedChart
#print ZilberPink.Energy.Characters.Equation.System.Labels.MarkedSubset
#check ZilberPink.Coordinates.atypicalLocus_of_dominating_comparisons
#print axioms ZilberPink.Coordinates.atypicalLocus_of_dominating_comparisons
#check ZilberPink.Coordinates.arithmeticFiniteness_of_dominating_comparisons
#print axioms ZilberPink.Coordinates.arithmeticFiniteness_of_dominating_comparisons
#check ZilberPink.Coordinates.Variation.finiteOptima_iff_surjective
#print axioms ZilberPink.Coordinates.Variation.finiteOptima_iff_surjective
#check ZilberPink.Coordinates.Variation.finiteOptima_iff_dominating_models
#print axioms ZilberPink.Coordinates.Variation.finiteOptima_iff_dominating_models
#check ZilberPink.Coordinates.FaithfulSpread.finiteTraceOrbit_iff_finiteIndex
#print axioms ZilberPink.Coordinates.FaithfulSpread.finiteTraceOrbit_iff_finiteIndex
#check ZilberPink.Coordinates.FaithfulSpread.finiteTraceOrbit_iff_dominant
#print axioms ZilberPink.Coordinates.FaithfulSpread.finiteTraceOrbit_iff_dominant
#check ZilberPink.Coordinates.FaithfulSpread.primitive_iff_dominant_betti
#print axioms ZilberPink.Coordinates.FaithfulSpread.primitive_iff_dominant_betti
#check ZilberPink.Coordinates.FaithfulSpread.finite_of_arithmeticCurve
#print axioms ZilberPink.Coordinates.FaithfulSpread.finite_of_arithmeticCurve
#check ZilberPink.Coordinates.AffineLine.ArithmeticChart.exists_horizontal
#print axioms ZilberPink.Coordinates.AffineLine.ArithmeticChart.exists_horizontal
#check ZilberPink.Coordinates.Variation.exists_proper_extension_finiteMonodromy
#print axioms ZilberPink.Coordinates.Variation.exists_proper_extension_finiteMonodromy
#check ZilberPink.Coordinates.Variation.exists_proper_variation_extension
#print axioms ZilberPink.Coordinates.Variation.exists_proper_variation_extension
#check ZilberPink.Coordinates.Variation.compact_closure_iff_torsionLocalMonodromy
#print axioms ZilberPink.Coordinates.Variation.compact_closure_iff_torsionLocalMonodromy
#check ZilberPink.Coordinates.Variation.proper_iff_infinite_monodromy
#print axioms ZilberPink.Coordinates.Variation.proper_iff_infinite_monodromy
#check ZilberPink.Energy.Dirichlet.Weighted.Packet.uniform_error
#print axioms ZilberPink.Energy.Dirichlet.Weighted.Packet.uniform_error
#check ZilberPink.Energy.Dirichlet.Weighted.iterate_mass
#print axioms ZilberPink.Energy.Dirichlet.Weighted.iterate_mass
#check ZilberPink.Energy.Dirichlet.Deformation.exists_smooth_competitors
#print axioms ZilberPink.Energy.Dirichlet.Deformation.exists_smooth_competitors
#check ZilberPink.Energy.Dirichlet.Deformation.exists_seed
#print axioms ZilberPink.Energy.Dirichlet.Deformation.exists_seed
#check ZilberPink.Energy.Dirichlet.Weighted.approxSteps_of_seeds
#print axioms ZilberPink.Energy.Dirichlet.Weighted.approxSteps_of_seeds
#check ZilberPink.Energy.Dirichlet.Deformation.wholeEnergy_locallyLipschitz
#print axioms ZilberPink.Energy.Dirichlet.Deformation.wholeEnergy_locallyLipschitz
#check ZilberPink.Energy.Dirichlet.Deformation.wholeEnergy_distribution
#print axioms ZilberPink.Energy.Dirichlet.Deformation.wholeEnergy_distribution
#check ZilberPink.Energy.Dirichlet.Deformation.wholeEnergy_reciprocal_sign
#print axioms ZilberPink.Energy.Dirichlet.Deformation.wholeEnergy_reciprocal_sign
#check ZilberPink.Energy.Characters.Family.reciprocalSign
#print axioms ZilberPink.Energy.Characters.Family.reciprocalSign
#check ZilberPink.Energy.Characters.Equation.eventually_finite_image
#print axioms ZilberPink.Energy.Characters.Equation.eventually_finite_image
#check ZilberPink.Energy.Characters.Family.stabilizer_of_positive_variation
#print axioms ZilberPink.Energy.Characters.Family.stabilizer_of_positive_variation
#check ZilberPink.Energy.Characters.Equation.eventually_fixed_marked
#print axioms ZilberPink.Energy.Characters.Equation.eventually_fixed_marked
#check ZilberPink.Energy.Characters.Equation.System.exists_chart_map
#print axioms ZilberPink.Energy.Characters.Equation.System.exists_chart_map
#check ZilberPink.Energy.Characters.Equation.System.Labels.fixed_of_markedSubset
#print axioms ZilberPink.Energy.Characters.Equation.System.Labels.fixed_of_markedSubset
#check ZilberPink.Energy.TrialSmooth.total_uniform
#print axioms ZilberPink.Energy.TrialSmooth.total_uniform
#print ZilberPink.Coordinates.ResidualIdealRealizations
#print ZilberPink.Coordinates.Variation.PositiveLine
#print ZilberPink.Coordinates.Variation.PositiveLine.Succeeds
#print ZilberPink.Coordinates.PositiveLineInputs
#print ZilberPink.Coordinates.ProjectiveModel.LineRestriction.Transport
#print ZilberPink.Coordinates.Variation.EscapeEquations
#print ZilberPink.Coordinates.ProjectiveModel.HasCrossingCover
#print ZilberPink.ComplexGerms.AttachedChart
#print ZilberPink.ComplexGerms.GenericOverAlgebraics
#print ZilberPink.ComplexGerms.ApproachingMap
#print ZilberPink.ComplexGerms.ApproachingTwists
#print ZilberPink.ComplexGerms.ArithmeticLeaf
#print ZilberPink.ComplexGerms.RestartCover
#print ZilberPink.ComplexGerms.PropagationData
#check ZilberPink.Coordinates.atypicalLocus_of_positive_line_inputs
#print axioms ZilberPink.Coordinates.atypicalLocus_of_positive_line_inputs
#check ZilberPink.Coordinates.Variation.exists_positive_residual_line
#print axioms ZilberPink.Coordinates.Variation.exists_positive_residual_line
#check ZilberPink.Coordinates.ProjectiveModel.LineRestriction.Transport.finiteTraceOrbit
#print axioms ZilberPink.Coordinates.ProjectiveModel.LineRestriction.Transport.finiteTraceOrbit
#check ZilberPink.Coordinates.ProjectiveModel.LineRestriction.Transport.betti_of_propagation
#print axioms ZilberPink.Coordinates.ProjectiveModel.LineRestriction.Transport.betti_of_propagation
#check ZilberPink.Coordinates.ProjectiveModel.LineRestriction.Transport.realization_of_propagation
#print axioms ZilberPink.Coordinates.ProjectiveModel.LineRestriction.Transport.realization_of_propagation
#check ZilberPink.Coordinates.ProjectiveModel.LineRestriction.period_pos
#print axioms ZilberPink.Coordinates.ProjectiveModel.LineRestriction.period_pos
#check ZilberPink.Coordinates.ModelObj.exists_equivariant_spread_map
#print axioms ZilberPink.Coordinates.ModelObj.exists_equivariant_spread_map
#check ZilberPink.Coordinates.RelativeLine.exists_diagram
#print axioms ZilberPink.Coordinates.RelativeLine.exists_diagram
#check ZilberPink.Coordinates.ProjectiveModel.LineRestriction.exists_transport
#print axioms ZilberPink.Coordinates.ProjectiveModel.LineRestriction.exists_transport
#check ZilberPink.Coordinates.RelativeLine.Diagram.exists_variation
#print axioms ZilberPink.Coordinates.RelativeLine.Diagram.exists_variation
#check ZilberPink.Coordinates.RelativeLine.Diagram.positive_label
#print axioms ZilberPink.Coordinates.RelativeLine.Diagram.positive_label
#check ZilberPink.ComplexGerms.ZerosAt.exists_attachedChart
#print axioms ZilberPink.ComplexGerms.ZerosAt.exists_attachedChart
#check ZilberPink.ComplexGerms.AttachedChart.frequently_slice
#print axioms ZilberPink.ComplexGerms.AttachedChart.frequently_slice
#check ZilberPink.ComplexGerms.RegularAt.image_of_rank
#print axioms ZilberPink.ComplexGerms.RegularAt.image_of_rank
#check ZilberPink.ComplexGerms.match_on_boundary
#print axioms ZilberPink.ComplexGerms.match_on_boundary
#check ZilberPink.ComplexGerms.ApproachingMap.of_regular
#print axioms ZilberPink.ComplexGerms.ApproachingMap.of_regular
#check ZilberPink.ComplexGerms.ApproachingTwists.not_isolated
#print axioms ZilberPink.ComplexGerms.ApproachingTwists.not_isolated
#check ZilberPink.ComplexGerms.ZerosAt.frequently_separated
#print axioms ZilberPink.ComplexGerms.ZerosAt.frequently_separated
#check ZilberPink.ComplexGerms.PropagationData.finiteIndex
#print axioms ZilberPink.ComplexGerms.PropagationData.finiteIndex
#check ZilberPink.Coordinates.Variation.subgroupLie_inf
#print axioms ZilberPink.Coordinates.Variation.subgroupLie_inf
#check ZilberPink.Coordinates.ModelObj.FactorwiseDominant.hodgeLifts
#print axioms ZilberPink.Coordinates.ModelObj.FactorwiseDominant.hodgeLifts
#check ZilberPink.Coordinates.ModelObj.hasHodgeLifts_of_curve
#print axioms ZilberPink.Coordinates.ModelObj.hasHodgeLifts_of_curve
#check ZilberPink.Coordinates.ModelObj.HasHodgeLifts.of_solvable_kernel
#print axioms ZilberPink.Coordinates.ModelObj.HasHodgeLifts.of_solvable_kernel
#check ZilberPink.Coordinates.ProjectiveModel.RegularInCharts.HasHodgeLifts.finiteKernel_iff_hodge
#print axioms ZilberPink.Coordinates.ProjectiveModel.RegularInCharts.HasHodgeLifts.finiteKernel_iff_hodge
#check ZilberPink.Coordinates.Variation.MovingLoopRealization.finiteKernelImage
#print axioms ZilberPink.Coordinates.Variation.MovingLoopRealization.finiteKernelImage
#check ZilberPink.Coordinates.Variation.detectedByTargets_iff_tuple
#print axioms ZilberPink.Coordinates.Variation.detectedByTargets_iff_tuple
#check ZilberPink.Coordinates.Variation.exists_residualMonodromy
#print axioms ZilberPink.Coordinates.Variation.exists_residualMonodromy
#check ZilberPink.Coordinates.Variation.ResidualMonodromy.unseen
#print axioms ZilberPink.Coordinates.Variation.ResidualMonodromy.unseen
#check ZilberPink.Coordinates.Variation.ResidualMonodromy.realization_iff
#print axioms ZilberPink.Coordinates.Variation.ResidualMonodromy.realization_iff
#check ZilberPink.Coordinates.remainingRealizations_iff_ideals
#print axioms ZilberPink.Coordinates.remainingRealizations_iff_ideals
#check ZilberPink.Coordinates.atypicalLocus_of_residual_ideals
#print axioms ZilberPink.Coordinates.atypicalLocus_of_residual_ideals
#check ZilberPink.Coordinates.Variation.analyticPeriodClosure_of_crossing
#print axioms ZilberPink.Coordinates.Variation.analyticPeriodClosure_of_crossing
#check ZilberPink.Coordinates.Variation.singular_proper_of_crossing
#print axioms ZilberPink.Coordinates.Variation.singular_proper_of_crossing
#check ZilberPink.Coordinates.Variation.isClosed_preimage_of_crossing
#print axioms ZilberPink.Coordinates.Variation.isClosed_preimage_of_crossing
#check ZilberPink.Coordinates.Variation.isClosed_domain_fiber_of_crossing
#print axioms ZilberPink.Coordinates.Variation.isClosed_domain_fiber_of_crossing
#check ZilberPink.Coordinates.Variation.domainGeometry_iff_escape
#print axioms ZilberPink.Coordinates.Variation.domainGeometry_iff_escape
#check ZilberPink.Coordinates.Variation.isClosed_orbitLocus_iff_escape
#print axioms ZilberPink.Coordinates.Variation.isClosed_orbitLocus_iff_escape
#check ZilberPink.Coordinates.Variation.cluster_iff_boundary
#print axioms ZilberPink.Coordinates.Variation.cluster_iff_boundary
#check ZilberPink.Coordinates.Variation.exists_partialPeriodExtension
#print axioms ZilberPink.Coordinates.Variation.exists_partialPeriodExtension
#check ZilberPink.Coordinates.Variation.analyticPeriodClosure_of_crossing_cover
#print axioms ZilberPink.Coordinates.Variation.analyticPeriodClosure_of_crossing_cover
#check ZilberPink.Coordinates.Variation.singular_proper_of_crossing_cover
#print axioms ZilberPink.Coordinates.Variation.singular_proper_of_crossing_cover
#check ZilberPink.Coordinates.Variation.isClosed_preimage_of_crossing_cover
#print axioms ZilberPink.Coordinates.Variation.isClosed_preimage_of_crossing_cover
#check ZilberPink.Coordinates.Variation.isClosed_domain_fiber_of_crossing_cover
#print axioms ZilberPink.Coordinates.Variation.isClosed_domain_fiber_of_crossing_cover
#check ZilberPink.Coordinates.Variation.diskTest_selection
#print axioms ZilberPink.Coordinates.Variation.diskTest_selection
#check ZilberPink.Coordinates.Variation.diskTest_orbitLocus
#print axioms ZilberPink.Coordinates.Variation.diskTest_orbitLocus
#check ZilberPink.Coordinates.Variation.diskTest_transported
#print axioms ZilberPink.Coordinates.Variation.diskTest_transported
#check ZilberPink.Coordinates.Variation.isClosed_inter_selection_one
#print axioms ZilberPink.Coordinates.Variation.isClosed_inter_selection_one
#check ZilberPink.Coordinates.Variation.isClosed_inter_orbitLocus_one
#print axioms ZilberPink.Coordinates.Variation.isClosed_inter_orbitLocus_one
#check ZilberPink.Coordinates.Variation.isClosed_inter_transported_one
#print axioms ZilberPink.Coordinates.Variation.isClosed_inter_transported_one
#check ZilberPink.Coordinates.Variation.exists_proper_extension_of_crossing
#print axioms ZilberPink.Coordinates.Variation.exists_proper_extension_of_crossing
#check ZilberPink.Coordinates.Variation.PartialPeriodExtension.germAnalytic
#print axioms ZilberPink.Coordinates.Variation.PartialPeriodExtension.germAnalytic
#check ZilberPink.Coordinates.Variation.PartialPeriodExtension.mem_iff_face_turns
#print axioms ZilberPink.Coordinates.Variation.PartialPeriodExtension.mem_iff_face_turns
#check ZilberPink.Coordinates.Variation.compact_closure_iff_finiteBoundaryCharts
#print axioms ZilberPink.Coordinates.Variation.compact_closure_iff_finiteBoundaryCharts
#check ZilberPink.Energy.Dirichlet.bochner
#print axioms ZilberPink.Energy.Dirichlet.bochner
#check ZilberPink.Energy.Dirichlet.HarmonicMetric.gradient_bound
#print axioms ZilberPink.Energy.Dirichlet.HarmonicMetric.gradient_bound
#check ZilberPink.Energy.Dirichlet.TraceDistance.lap_delta
#print axioms ZilberPink.Energy.Dirichlet.TraceDistance.lap_delta
#check ZilberPink.Energy.Dirichlet.HarmonicMetric.distance_bound
#print axioms ZilberPink.Energy.Dirichlet.HarmonicMetric.distance_bound
#check ZilberPink.Energy.Dirichlet.HarmonicMetric.unique
#print axioms ZilberPink.Energy.Dirichlet.HarmonicMetric.unique
#check ZilberPink.Energy.Dirichlet.RegularBoundary.uniform_bounds
#print axioms ZilberPink.Energy.Dirichlet.RegularBoundary.uniform_bounds
#check ZilberPink.Energy.Dirichlet.RegularBoundary.family_bounds
#print axioms ZilberPink.Energy.Dirichlet.RegularBoundary.family_bounds
#check ZilberPink.Energy.Dirichlet.Deformation.exists_regular_round
#print axioms ZilberPink.Energy.Dirichlet.Deformation.exists_regular_round
#check ZilberPink.Energy.Dirichlet.Weighted.Trials.drift_bound
#print axioms ZilberPink.Energy.Dirichlet.Weighted.Trials.drift_bound
#check ZilberPink.Energy.Dirichlet.Weighted.Trials.lap_bound
#print axioms ZilberPink.Energy.Dirichlet.Weighted.Trials.lap_bound
#check ZilberPink.Energy.Dirichlet.Weighted.DD_average
#print axioms ZilberPink.Energy.Dirichlet.Weighted.DD_average
#check ZilberPink.Energy.Dirichlet.Weighted.Trials.margin_jet
#print axioms ZilberPink.Energy.Dirichlet.Weighted.Trials.margin_jet
#check ZilberPink.Energy.Dirichlet.Weighted.Trials.comparison
#print axioms ZilberPink.Energy.Dirichlet.Weighted.Trials.comparison
#check ZilberPink.Energy.Dirichlet.Weighted.JetBound.mixtures
#print axioms ZilberPink.Energy.Dirichlet.Weighted.JetBound.mixtures
#check ZilberPink.Energy.Dirichlet.Weighted.distribution_of_steps
#print axioms ZilberPink.Energy.Dirichlet.Weighted.distribution_of_steps
#check ZilberPink.Energy.Characters.sign_of_mesh_comparisons
#print axioms ZilberPink.Energy.Characters.sign_of_mesh_comparisons
#print ZilberPink.Coordinates.RemainingRealizations
#print ZilberPink.Coordinates.ArithmeticPowerComparisons
#print ZilberPink.Coordinates.HigherGeometryBeyondFiniteBoundary
#print ZilberPink.Coordinates.ModelObj.HasDominantTarget
#print ZilberPink.Coordinates.Variation.FiniteKernelImage
#print ZilberPink.Coordinates.Variation.HasFiniteBoundaryPullback
#print ZilberPink.Energy.Characters.Family.HasRoundHarmonic
#print ZilberPink.Energy.Characters.Equation.System
#print ZilberPink.Energy.Characters.Equation.System.Labels
#print ZilberPink.Energy.Characters.Equation.System.Labels.FiniteNear
#print ZilberPink.Energy.Characters.NearTrace
#check ZilberPink.Coordinates.ModelObj.exists_exact_spread_map
#print axioms ZilberPink.Coordinates.ModelObj.exists_exact_spread_map
#check ZilberPink.Coordinates.ModelObj.spreadsMap_of_injective
#print axioms ZilberPink.Coordinates.ModelObj.spreadsMap_of_injective
#check ZilberPink.Coordinates.FaithfulSpread.DeckRetraction.on_fiber
#print axioms ZilberPink.Coordinates.FaithfulSpread.DeckRetraction.on_fiber
#check ZilberPink.Coordinates.ModelObj.exists_cover_horizontal_spread
#print axioms ZilberPink.Coordinates.ModelObj.exists_cover_horizontal_spread
#check ZilberPink.Trace.SplitExact.exists_primitive_inclusion
#print axioms ZilberPink.Trace.SplitExact.exists_primitive_inclusion
#check ZilberPink.Coordinates.FaithfulSpread.finite_iff_primitive
#print axioms ZilberPink.Coordinates.FaithfulSpread.finite_iff_primitive
#check ZilberPink.Coordinates.Variation.finite_spread_iff_stableBetti
#print axioms ZilberPink.Coordinates.Variation.finite_spread_iff_stableBetti
#check ZilberPink.Coordinates.ModelObj.exists_virtual_spread
#print axioms ZilberPink.Coordinates.ModelObj.exists_virtual_spread
#check ZilberPink.Coordinates.ProjectiveModel.RegularInCharts.exists_multisection
#print axioms ZilberPink.Coordinates.ProjectiveModel.RegularInCharts.exists_multisection
#check ZilberPink.Coordinates.ProjectiveModel.RegularInCharts.finiteIndex_of_denseRange
#print axioms ZilberPink.Coordinates.ProjectiveModel.RegularInCharts.finiteIndex_of_denseRange
#check ZilberPink.Coordinates.Variation.MonodromySplit.finiteKernel_iff_betti
#print axioms ZilberPink.Coordinates.Variation.MonodromySplit.finiteKernel_iff_betti
#check ZilberPink.Coordinates.Variation.MonodromySplit.finiteKernel_iff_hodge
#print axioms ZilberPink.Coordinates.Variation.MonodromySplit.finiteKernel_iff_hodge
#check ZilberPink.Coordinates.Variation.MonodromySplit.exists_dominant_comparison
#print axioms ZilberPink.Coordinates.Variation.MonodromySplit.exists_dominant_comparison
#check ZilberPink.Coordinates.Variation.finiteKernelImage_of_solvable
#print axioms ZilberPink.Coordinates.Variation.finiteKernelImage_of_solvable
#check ZilberPink.Coordinates.Variation.FiniteKernelImage.exists_realization
#print axioms ZilberPink.Coordinates.Variation.FiniteKernelImage.exists_realization
#check ZilberPink.Coordinates.ModelObj.exists_dominant_spread
#print axioms ZilberPink.Coordinates.ModelObj.exists_dominant_spread
#check ZilberPink.Energy.Dirichlet.Trial.localMinimum
#print axioms ZilberPink.Energy.Dirichlet.Trial.localMinimum
#check ZilberPink.Energy.Dirichlet.MinimizingMotion.stationaryAt
#print axioms ZilberPink.Energy.Dirichlet.MinimizingMotion.stationaryAt
#check ZilberPink.Energy.Dirichlet.StationaryAt.variation_shift
#print axioms ZilberPink.Energy.Dirichlet.StationaryAt.variation_shift
#check ZilberPink.Energy.Dirichlet.MinimizingExhaustion.stationaryApprox
#print axioms ZilberPink.Energy.Dirichlet.MinimizingExhaustion.stationaryApprox
#check ZilberPink.Energy.Characters.Family.sign_of_minimizing_exhaustions
#print axioms ZilberPink.Energy.Characters.Family.sign_of_minimizing_exhaustions
#check ZilberPink.Energy.Dirichlet.round_exhausts
#print axioms ZilberPink.Energy.Dirichlet.round_exhausts
#check ZilberPink.Energy.Dirichlet.exists_deformation
#print axioms ZilberPink.Energy.Dirichlet.exists_deformation
#check ZilberPink.Energy.Dirichlet.SmoothSolutions.motion
#print axioms ZilberPink.Energy.Dirichlet.SmoothSolutions.motion
#check ZilberPink.Energy.Characters.Family.wholeEnergy_deformation
#print axioms ZilberPink.Energy.Characters.Family.wholeEnergy_deformation
#check ZilberPink.Energy.Characters.Family.exists_round_data
#print axioms ZilberPink.Energy.Characters.Family.exists_round_data
#check ZilberPink.Energy.Characters.Family.sign_of_round_solutions
#print axioms ZilberPink.Energy.Characters.Family.sign_of_round_solutions
#check ZilberPink.Energy.Dirichlet.Comparison.tension_eq
#print axioms ZilberPink.Energy.Dirichlet.Comparison.tension_eq
#check ZilberPink.Energy.Dirichlet.Comparison.lower
#print axioms ZilberPink.Energy.Dirichlet.Comparison.lower
#check ZilberPink.Energy.Dirichlet.Comparison.differential_bound
#print axioms ZilberPink.Energy.Dirichlet.Comparison.differential_bound
#check ZilberPink.Energy.Dirichlet.Comparison.Pair.energy_nonneg
#print axioms ZilberPink.Energy.Dirichlet.Comparison.Pair.energy_nonneg
#check ZilberPink.Energy.Dirichlet.HarmonicMetric.minimum
#print axioms ZilberPink.Energy.Dirichlet.HarmonicMetric.minimum
#check ZilberPink.Energy.Dirichlet.wholeEnergy_eq_of_harmonic
#print axioms ZilberPink.Energy.Dirichlet.wholeEnergy_eq_of_harmonic
#check ZilberPink.Energy.Dirichlet.Deformation.RoundHarmonic.roundSolutions
#print axioms ZilberPink.Energy.Dirichlet.Deformation.RoundHarmonic.roundSolutions
#check ZilberPink.Energy.Characters.Family.sign_of_round_harmonic
#print axioms ZilberPink.Energy.Characters.Family.sign_of_round_harmonic
#check ZilberPink.Coordinates.atypicalLocus_of_remaining_inputs
#print axioms ZilberPink.Coordinates.atypicalLocus_of_remaining_inputs
#check ZilberPink.Coordinates.atypicalLocus_of_comparison_and_boundary
#print axioms ZilberPink.Coordinates.atypicalLocus_of_comparison_and_boundary
#check ZilberPink.Coordinates.Variation.trivialLocalMonodromy_iff
#print axioms ZilberPink.Coordinates.Variation.trivialLocalMonodromy_iff
#check ZilberPink.Coordinates.Variation.geometry_of_codimension
#print axioms ZilberPink.Coordinates.Variation.geometry_of_codimension
#check ZilberPink.Coordinates.Variation.TorsionLocalMonodromy.geometry
#print axioms ZilberPink.Coordinates.Variation.TorsionLocalMonodromy.geometry
#check ZilberPink.Coordinates.ProjectiveModel.coordinateBoundary_iff_transverse
#print axioms ZilberPink.Coordinates.ProjectiveModel.coordinateBoundary_iff_transverse
#check ZilberPink.Coordinates.higherPeriodGeometry_iff_beyond_finite_boundary
#print axioms ZilberPink.Coordinates.higherPeriodGeometry_iff_beyond_finite_boundary
#check ZilberPink.Energy.Characters.Family.stabilizer_relabel
#print axioms ZilberPink.Energy.Characters.Family.stabilizer_relabel
#check ZilberPink.Energy.Characters.Family.near_trace
#print axioms ZilberPink.Energy.Characters.Family.near_trace
#check ZilberPink.Energy.Characters.Equation.Slice.small
#print axioms ZilberPink.Energy.Characters.Equation.Slice.small
#check ZilberPink.Energy.Characters.Equation.SmallEquation.branch
#print axioms ZilberPink.Energy.Characters.Equation.SmallEquation.branch
#check ZilberPink.Energy.Characters.Equation.System.component
#print axioms ZilberPink.Energy.Characters.Equation.System.component
#check ZilberPink.Energy.Characters.Equation.System.algebraic
#print axioms ZilberPink.Energy.Characters.Equation.System.algebraic
#check ZilberPink.Energy.Characters.Equation.System.smooth_dim
#print axioms ZilberPink.Energy.Characters.Equation.System.smooth_dim
#check ZilberPink.Energy.Characters.Equation.System.image_dimension
#print axioms ZilberPink.Energy.Characters.Equation.System.image_dimension
#check ZilberPink.Energy.Characters.Equation.eventually_fixed_near
#print axioms ZilberPink.Energy.Characters.Equation.eventually_fixed_near
#check ZilberPink.Energy.Characters.Equation.eventually_finite_on_image
#print axioms ZilberPink.Energy.Characters.Equation.eventually_finite_on_image
#print ZilberPink.Coordinates.CurveAndHigherComparisons
#print ZilberPink.Coordinates.InducedCurveAndHigherComparisons
#print ZilberPink.Coordinates.FaithfulSpread.MovingLift.HasFlags
#print ZilberPink.Energy.Dirichlet.LocalLimits
#print ZilberPink.Energy.Characters.Equation.DataAt
#check ZilberPink.Coordinates.Variation.finiteOptima_of_faithful_characters
#print axioms ZilberPink.Coordinates.Variation.finiteOptima_of_faithful_characters
#check ZilberPink.Coordinates.FaithfulSpread.completed_exact
#print axioms ZilberPink.Coordinates.FaithfulSpread.completed_exact
#check ZilberPink.Coordinates.FaithfulSpread.rational_iff_dyadic_extension
#print axioms ZilberPink.Coordinates.FaithfulSpread.rational_iff_dyadic_extension
#check ZilberPink.Coordinates.FaithfulSpread.extensions_of_finite_orbit
#print axioms ZilberPink.Coordinates.FaithfulSpread.extensions_of_finite_orbit
#check ZilberPink.Coordinates.FaithfulSpread.finite_iff_integral_inclusion
#print axioms ZilberPink.Coordinates.FaithfulSpread.finite_iff_integral_inclusion
#check ZilberPink.Coordinates.FaithfulSpread.finite_iff_complex_inclusion
#print axioms ZilberPink.Coordinates.FaithfulSpread.finite_iff_complex_inclusion
#check ZilberPink.Coordinates.Variation.exists_deckFiltration_iff
#print axioms ZilberPink.Coordinates.Variation.exists_deckFiltration_iff
#check ZilberPink.Coordinates.FaithfulSpread.MovingLift.exists_comparison
#print axioms ZilberPink.Coordinates.FaithfulSpread.MovingLift.exists_comparison
#check ZilberPink.Coordinates.Variation.finiteOptima_of_faithful_induction
#print axioms ZilberPink.Coordinates.Variation.finiteOptima_of_faithful_induction
#check ZilberPink.Coordinates.atypicalLocus_of_induced_comparisons
#print axioms ZilberPink.Coordinates.atypicalLocus_of_induced_comparisons
#check ZilberPink.Coordinates.ModelObj.exists_stable_horizontal_spread
#print axioms ZilberPink.Coordinates.ModelObj.exists_stable_horizontal_spread
#check ZilberPink.Coordinates.ModelObj.exists_spread_pullbacks
#print axioms ZilberPink.Coordinates.ModelObj.exists_spread_pullbacks
#check ZilberPink.Coordinates.ModelObj.exists_cover_spread
#print axioms ZilberPink.Coordinates.ModelObj.exists_cover_spread
#check ZilberPink.Coordinates.DirectImage.Charts.finiteOptima
#print axioms ZilberPink.Coordinates.DirectImage.Charts.finiteOptima
#check ZilberPink.Energy.Dirichlet.curvature
#print axioms ZilberPink.Energy.Dirichlet.curvature
#check ZilberPink.Energy.Dirichlet.density_comp
#print axioms ZilberPink.Energy.Dirichlet.density_comp
#check ZilberPink.Energy.Dirichlet.LocalMinimum.harmonic
#print axioms ZilberPink.Energy.Dirichlet.LocalMinimum.harmonic
#check ZilberPink.Energy.Dirichlet.stationaryAt_of_minimizing_motion
#print axioms ZilberPink.Energy.Dirichlet.stationaryAt_of_minimizing_motion
#check ZilberPink.Energy.PlaneAtlas.exists_flux_of_stationary_limit
#print axioms ZilberPink.Energy.PlaneAtlas.exists_flux_of_stationary_limit
#check ZilberPink.Energy.Characters.Family.sign_of_local_limits
#print axioms ZilberPink.Energy.Characters.Family.sign_of_local_limits
#check ZilberPink.Energy.Characters.Family.sign_of_raw_limits
#print axioms ZilberPink.Energy.Characters.Family.sign_of_raw_limits
#check ZilberPink.Energy.Dirichlet.exists_cutoffSequence
#print axioms ZilberPink.Energy.Dirichlet.exists_cutoffSequence
#check ZilberPink.Energy.Dirichlet.total_clipped
#print axioms ZilberPink.Energy.Dirichlet.total_clipped
#check ZilberPink.Energy.Dirichlet.total_joined
#print axioms ZilberPink.Energy.Dirichlet.total_joined
#check ZilberPink.Energy.Dirichlet.exists_compact_trial
#print axioms ZilberPink.Energy.Dirichlet.exists_compact_trial
#check ZilberPink.Energy.Dirichlet.Trial.patched_tendsto
#print axioms ZilberPink.Energy.Dirichlet.Trial.patched_tendsto
#check ZilberPink.Energy.Dirichlet.boundaryEnergy_eq
#print axioms ZilberPink.Energy.Dirichlet.boundaryEnergy_eq
#check ZilberPink.Energy.Dirichlet.boundaryEnergy_tendsto
#print axioms ZilberPink.Energy.Dirichlet.boundaryEnergy_tendsto
#check ZilberPink.Coordinates.atypicalLocus_of_curves_and_higher
#print axioms ZilberPink.Coordinates.atypicalLocus_of_curves_and_higher
#check ZilberPink.Coordinates.atypicalLocus_of_induced_curves_and_higher
#print axioms ZilberPink.Coordinates.atypicalLocus_of_induced_curves_and_higher
#check ZilberPink.Coordinates.Variation.exists_curve_factor
#print axioms ZilberPink.Coordinates.Variation.exists_curve_factor
#check ZilberPink.Coordinates.Variation.PeriodCurveFactor.flat_moving
#print axioms ZilberPink.Coordinates.Variation.PeriodCurveFactor.flat_moving
#check ZilberPink.Coordinates.Variation.finite_union_iff_nonconstant_curve
#print axioms ZilberPink.Coordinates.Variation.finite_union_iff_nonconstant_curve
#check ZilberPink.Coordinates.Variation.finiteOptima_of_curve_measurements
#print axioms ZilberPink.Coordinates.Variation.finiteOptima_of_curve_measurements
#check ZilberPink.Energy.Characters.Family.reached_total
#print axioms ZilberPink.Energy.Characters.Family.reached_total
#check ZilberPink.Energy.Characters.Family.mem_stabilizer
#print axioms ZilberPink.Energy.Characters.Family.mem_stabilizer
#check ZilberPink.Energy.Characters.Family.finite_matrixLabel_iff
#print axioms ZilberPink.Energy.Characters.Family.finite_matrixLabel_iff
#check ZilberPink.Energy.Characters.Family.reduced_index
#print axioms ZilberPink.Energy.Characters.Family.reduced_index
#check ZilberPink.Energy.Characters.Family.degree_index
#print axioms ZilberPink.Energy.Characters.Family.degree_index
#check ZilberPink.Energy.Characters.Family.finite_orbit_of_pull
#print axioms ZilberPink.Energy.Characters.Family.finite_orbit_of_pull
#check ZilberPink.Energy.Characters.Equation.root_of_height
#print axioms ZilberPink.Energy.Characters.Equation.root_of_height
#check ZilberPink.Energy.Characters.Configuration.fixed_of_estimates
#print axioms ZilberPink.Energy.Characters.Configuration.fixed_of_estimates
#print ZilberPink.Coordinates.FaithfulComparisons
#print ZilberPink.Coordinates.FaithfulSpread
#print ZilberPink.Energy.Dirichlet.Family
#print ZilberPink.Energy.Dirichlet.Family.energy
#print ZilberPink.Energy.Dirichlet.Centered
#print ZilberPink.Energy.Dirichlet.MetricGerm
#check ZilberPink.Coordinates.ModelObj.exists_faithful_piece
#print axioms ZilberPink.Coordinates.ModelObj.exists_faithful_piece
#check ZilberPink.Coordinates.Variation.finiteOptima_iff_faithful_pullbacks
#print axioms ZilberPink.Coordinates.Variation.finiteOptima_iff_faithful_pullbacks
#check ZilberPink.Coordinates.FaithfulComparisons.finiteOptima
#print axioms ZilberPink.Coordinates.FaithfulComparisons.finiteOptima
#check ZilberPink.Coordinates.arithmeticFiniteness_of_faithful_comparisons
#print axioms ZilberPink.Coordinates.arithmeticFiniteness_of_faithful_comparisons
#check ZilberPink.Coordinates.atypicalLocus_of_faithful_comparisons
#print axioms ZilberPink.Coordinates.atypicalLocus_of_faithful_comparisons
#check ZilberPink.Energy.Dirichlet.Family.first_variation
#print axioms ZilberPink.Energy.Dirichlet.Family.first_variation
#check ZilberPink.Energy.Dirichlet.Family.second_variation
#print axioms ZilberPink.Energy.Dirichlet.Family.second_variation
#check ZilberPink.Energy.Dirichlet.Family.variation_inequality
#print axioms ZilberPink.Energy.Dirichlet.Family.variation_inequality
#check ZilberPink.PathCover.exists_relative_injective
#print axioms ZilberPink.PathCover.exists_relative_injective
#check ZilberPink.PathCover.exists_relative_split
#print axioms ZilberPink.PathCover.exists_relative_split
#check ZilberPink.Energy.Characters.Family.stabilizer_of_zero
#print axioms ZilberPink.Energy.Characters.Family.stabilizer_of_zero
#print ZilberPink.Energy.Characters.Family
#print ZilberPink.Energy.Characters.Family.Branches
#print ZilberPink.Energy.Characters.Positive
#print ZilberPink.Energy.Characters.Realizes
#print ZilberPink.Energy.Characters.TraceOver
#print ZilberPink.Energy.Characters.Family.energy
#print ZilberPink.Energy.Characters.Family.stabilizer
#print ZilberPink.Energy.Characters.Family.EnoughPrecision
#print ZilberPink.Energy.Characters.Family.Separates
#print ZilberPink.Energy.Characters.ReciprocalSign
#print ZilberPink.Energy.Characters.Bounds
#print ZilberPink.Energy.Characters.UniformAt
#print ZilberPink.Energy.Characters.Family.HeightBound
#print ZilberPink.Energy.Characters.Equation.Bounded
#print ZilberPink.Energy.Characters.Equation.Marked
#print ZilberPink.Coordinates.Variation.PeriodCurveModel
#check ZilberPink.Energy.Characters.Change.loops_coherent
#print axioms ZilberPink.Energy.Characters.Change.loops_coherent
#check ZilberPink.Energy.Characters.Family.exists_chart
#print axioms ZilberPink.Energy.Characters.Family.exists_chart
#check ZilberPink.Energy.Characters.Sheets.covering
#print axioms ZilberPink.Energy.Characters.Sheets.covering
#check ZilberPink.Energy.Characters.Family.cover_projected
#print axioms ZilberPink.Energy.Characters.Family.cover_projected
#check ZilberPink.Energy.Characters.Family.joined_start
#print axioms ZilberPink.Energy.Characters.Family.joined_start
#check ZilberPink.Energy.Characters.initial_character
#print axioms ZilberPink.Energy.Characters.initial_character
#check ZilberPink.Energy.Characters.integral_character
#print axioms ZilberPink.Energy.Characters.integral_character
#check ZilberPink.Energy.Characters.Family.energy_pos
#print axioms ZilberPink.Energy.Characters.Family.energy_pos
#check ZilberPink.Energy.Characters.Family.surjective_mapSystem
#print axioms ZilberPink.Energy.Characters.Family.surjective_mapSystem
#check ZilberPink.Energy.Characters.Family.finite_reduced
#print axioms ZilberPink.Energy.Characters.Family.finite_reduced
#check ZilberPink.Energy.Characters.Family.degree_product
#print axioms ZilberPink.Energy.Characters.Family.degree_product
#check ZilberPink.Energy.Characters.Family.Branches.lift_disk
#print axioms ZilberPink.Energy.Characters.Family.Branches.lift_disk
#check ZilberPink.Energy.Characters.Family.regular_energy
#print axioms ZilberPink.Energy.Characters.Family.regular_energy
#check ZilberPink.Energy.Characters.Family.gradient_disk
#print axioms ZilberPink.Energy.Characters.Family.gradient_disk
#check ZilberPink.Energy.Characters.Family.low_fibers
#print axioms ZilberPink.Energy.Characters.Family.low_fibers
#check ZilberPink.Energy.Characters.Family.degree_eq_of_flux
#print axioms ZilberPink.Energy.Characters.Family.degree_eq_of_flux
#check ZilberPink.Energy.Characters.Family.bijective_of_sign
#print axioms ZilberPink.Energy.Characters.Family.bijective_of_sign
#check ZilberPink.Energy.Characters.Equation.Bounded.estimate
#print axioms ZilberPink.Energy.Characters.Equation.Bounded.estimate
#check ZilberPink.Energy.Characters.Family.heightBound_of_equations
#print axioms ZilberPink.Energy.Characters.Family.heightBound_of_equations
#check ZilberPink.Energy.Characters.uniform_precision
#print axioms ZilberPink.Energy.Characters.uniform_precision
#check ZilberPink.Energy.Characters.eventually_uniform
#print axioms ZilberPink.Energy.Characters.eventually_uniform
#check ZilberPink.Energy.Characters.Family.stabilizer_of_variation
#print axioms ZilberPink.Energy.Characters.Family.stabilizer_of_variation
#check ZilberPink.PathCover.word_disks
#print axioms ZilberPink.PathCover.word_disks
#check ZilberPink.PathCover.uniform_word_disks
#print axioms ZilberPink.PathCover.uniform_word_disks
#check ZilberPink.PathCover.reachedFiber_of_wordDepth
#print axioms ZilberPink.PathCover.reachedFiber_of_wordDepth
#check ZilberPink.PathCover.wordDepth_polynomial
#print axioms ZilberPink.PathCover.wordDepth_polynomial
#check ZilberPink.Coordinates.ModelObj.exists_coordinate_cover
#print axioms ZilberPink.Coordinates.ModelObj.exists_coordinate_cover
#check ZilberPink.PathCover.exists_relative_exact
#print axioms ZilberPink.PathCover.exists_relative_exact
#check ZilberPink.Coordinates.ModelObj.exists_exact_pointedSpread
#print axioms ZilberPink.Coordinates.ModelObj.exists_exact_pointedSpread
#check ZilberPink.Coordinates.Variation.finiteOptima_of_dense_covers
#print axioms ZilberPink.Coordinates.Variation.finiteOptima_of_dense_covers
#check ZilberPink.Coordinates.Variation.exists_period_curve_model
#print axioms ZilberPink.Coordinates.Variation.exists_period_curve_model
#print ZilberPink.Energy.Motion.Markings
#print ZilberPink.Energy.Motion.Nearby
#print ZilberPink.Energy.Motion.Punctures
#print ZilberPink.Energy.Motion.gradientCost
#print ZilberPink.Coordinates.PointedSpread
#print ZilberPink.Energy.Cutoff.CuspScale
#check ZilberPink.Energy.Motion.Markings.with_cutoff
#print axioms ZilberPink.Energy.Motion.Markings.with_cutoff
#check ZilberPink.Energy.Motion.Markings.gradient_disk
#print axioms ZilberPink.Energy.Motion.Markings.gradient_disk
#check ZilberPink.Energy.Motion.Punctures.log_energy_disk
#print axioms ZilberPink.Energy.Motion.Punctures.log_energy_disk
#check ZilberPink.Energy.Motion.Punctures.lift_disk
#print axioms ZilberPink.Energy.Motion.Punctures.lift_disk
#check ZilberPink.Energy.Motion.Extends.motions
#print axioms ZilberPink.Energy.Motion.Extends.motions
#check ZilberPink.Energy.Motion.extends_unit
#print axioms ZilberPink.Energy.Motion.extends_unit
#check ZilberPink.Coordinates.ModelObj.exists_pointedSpread
#print axioms ZilberPink.Coordinates.ModelObj.exists_pointedSpread
#check ZilberPink.Coordinates.PointedSpread.regular_iff
#print axioms ZilberPink.Coordinates.PointedSpread.regular_iff
#check ZilberPink.Coordinates.ProjectiveModel.RegularInCharts.dimension_gain_envelope
#print axioms ZilberPink.Coordinates.ProjectiveModel.RegularInCharts.dimension_gain_envelope
#check ZilberPink.Coordinates.ProjectiveModel.StableOverAlgebraics.exists_solution_of_mem_closure
#print axioms ZilberPink.Coordinates.ProjectiveModel.StableOverAlgebraics.exists_solution_of_mem_closure
#check ZilberPink.Specialization.exists_arithmeticAut
#print axioms ZilberPink.Specialization.exists_arithmeticAut
#check ZilberPink.Coordinates.Variation.isClosed_period_relation_one
#print axioms ZilberPink.Coordinates.Variation.isClosed_period_relation_one
#check ZilberPink.Coordinates.Variation.diskTest_equal_period
#print axioms ZilberPink.Coordinates.Variation.diskTest_equal_period
#check ZilberPink.Coordinates.Variation.isClosed_equal_period_one
#print axioms ZilberPink.Coordinates.Variation.isClosed_equal_period_one
#check ZilberPink.Coordinates.Variation.degreeCut_period_fibers_one
#print axioms ZilberPink.Coordinates.Variation.degreeCut_period_fibers_one
#check ZilberPink.Coordinates.Variation.bound_period_fibers_one
#print axioms ZilberPink.Coordinates.Variation.bound_period_fibers_one
#check ZilberPink.Coordinates.Variation.bound_period_component_sections_one
#print axioms ZilberPink.Coordinates.Variation.bound_period_component_sections_one
#check ZilberPink.Coordinates.Variation.exists_dominant_period_curve
#print axioms ZilberPink.Coordinates.Variation.exists_dominant_period_curve
#check ZilberPink.Coordinates.Variation.MonodromySplit.eq_one_of_local_bracket
#print axioms ZilberPink.Coordinates.Variation.MonodromySplit.eq_one_of_local_bracket
#check ZilberPink.Fuchsian.unique_of_moving
#print axioms ZilberPink.Fuchsian.unique_of_moving
#check ZilberPink.Fuchsian.Horizontal.conjugate_equation
#print axioms ZilberPink.Fuchsian.Horizontal.conjugate_equation
#check ZilberPink.Fuchsian.arithmetic_of_logarithmic_moving
#print axioms ZilberPink.Fuchsian.arithmetic_of_logarithmic_moving
#check ZilberPink.Fuchsian.exists_arithmetic_filtered_lie_iso
#print axioms ZilberPink.Fuchsian.exists_arithmetic_filtered_lie_iso
#check ZilberPink.Schottky.norm_deriv_le
#print axioms ZilberPink.Schottky.norm_deriv_le
#check ZilberPink.Schottky.norm_secant_sub_le
#print axioms ZilberPink.Schottky.norm_secant_sub_le
#check ZilberPink.Schottky.exists_punctured_disk
#print axioms ZilberPink.Schottky.exists_punctured_disk
#check ZilberPink.Energy.Motion.consistent_deriv
#print axioms ZilberPink.Energy.Motion.consistent_deriv
#check ZilberPink.Energy.Motion.consistent_of_punctured_disk
#print axioms ZilberPink.Energy.Motion.consistent_of_punctured_disk
#check ZilberPink.Energy.Cut.MarkedMotion.marked_base
#print axioms ZilberPink.Energy.Cut.MarkedMotion.marked_base
#check ZilberPink.Energy.Cut.wholeEnergy_moveCover_eq
#print axioms ZilberPink.Energy.Cut.wholeEnergy_moveCover_eq
#check ZilberPink.Energy.Cutoff.CuspScale.area
#print axioms ZilberPink.Energy.Cutoff.CuspScale.area
#check ZilberPink.Energy.Cutoff.CuspScale.exists_planarCutoff
#print axioms ZilberPink.Energy.Cutoff.CuspScale.exists_planarCutoff
#check ZilberPink.Energy.Cutoff.CuspScale.nonempty_of_nonempty
#print axioms ZilberPink.Energy.Cutoff.CuspScale.nonempty_of_nonempty
#check ZilberPink.Energy.Cutoff.CuspScale.exists_uniform_disk
#print axioms ZilberPink.Energy.Cutoff.CuspScale.exists_uniform_disk
#check ZilberPink.Energy.Cutoff.CuspScale.uniform_area
#print axioms ZilberPink.Energy.Cutoff.CuspScale.uniform_area
#check ZilberPink.Energy.Cutoff.CuspScale.exists_uniform_cutoff
#print axioms ZilberPink.Energy.Cutoff.CuspScale.exists_uniform_cutoff
#print ZilberPink.Coordinates.HigherPeriodGeometry
#print ZilberPink.Coordinates.SplitLimit.GradedEnd
#print ZilberPink.Coordinates.SplitLimit.GradedEnd.Tests
#print ZilberPink.Coordinates.LogPair.Rigidity
#check ZilberPink.Coordinates.atypicalLocus_of_comparison_and_higher_geometry
#print axioms ZilberPink.Coordinates.atypicalLocus_of_comparison_and_higher_geometry
#check ZilberPink.Coordinates.atypicalLocus_of_adjoint_and_higher_geometry
#print axioms ZilberPink.Coordinates.atypicalLocus_of_adjoint_and_higher_geometry
#check ZilberPink.Coordinates.arithmeticFiniteness_of_comparison_and_higher_geometry
#print axioms ZilberPink.Coordinates.arithmeticFiniteness_of_comparison_and_higher_geometry
#check ZilberPink.Coordinates.noncompactGeometry_iff_higher
#print axioms ZilberPink.Coordinates.noncompactGeometry_iff_higher
#check ZilberPink.Coordinates.Variation.MonodromySplit.small_every_level
#print axioms ZilberPink.Coordinates.Variation.MonodromySplit.small_every_level
#check ZilberPink.Coordinates.Variation.small_monodromy_every_level
#print axioms ZilberPink.Coordinates.Variation.small_monodromy_every_level
#check ZilberPink.Coordinates.Variation.domainGeometry_one
#print axioms ZilberPink.Coordinates.Variation.domainGeometry_one
#check ZilberPink.Coordinates.Variation.closedTransported_one
#print axioms ZilberPink.Coordinates.Variation.closedTransported_one
#check ZilberPink.Coordinates.Variation.boundedComponents_one
#print axioms ZilberPink.Coordinates.Variation.boundedComponents_one
#check ZilberPink.Coordinates.Variation.finite_union_iff_curve_optima_one
#print axioms ZilberPink.Coordinates.Variation.finite_union_iff_curve_optima_one
#check ZilberPink.Coordinates.Variation.finite_union_iff_exceptional_periods_one
#print axioms ZilberPink.Coordinates.Variation.finite_union_iff_exceptional_periods_one
#check ZilberPink.Coordinates.Variation.chosenConclusion_iff_finiteOptima_one
#print axioms ZilberPink.Coordinates.Variation.chosenConclusion_iff_finiteOptima_one
#check ZilberPink.Coordinates.Variation.finite_singular_one
#print axioms ZilberPink.Coordinates.Variation.finite_singular_one
#check ZilberPink.Coordinates.Variation.isClosed_hodgeSingular_preimage_one
#print axioms ZilberPink.Coordinates.Variation.isClosed_hodgeSingular_preimage_one
#check ZilberPink.Coordinates.LogPair.rigidity
#print axioms ZilberPink.Coordinates.LogPair.rigidity
#check ZilberPink.Coordinates.SplitLimit.GradedEnd.Match.of_comparable
#print axioms ZilberPink.Coordinates.SplitLimit.GradedEnd.Match.of_comparable
#check ZilberPink.Coordinates.SplitLimit.GradedEnd.Match.eq_zero_of_small
#print axioms ZilberPink.Coordinates.SplitLimit.GradedEnd.Match.eq_zero_of_small
#check ZilberPink.Coordinates.WeightEstimate.Chains.exists_limitFlag
#print axioms ZilberPink.Coordinates.WeightEstimate.Chains.exists_limitFlag
#check ZilberPink.Coordinates.Variation.LogDisk.Lift.exists_leading
#print axioms ZilberPink.Coordinates.Variation.LogDisk.Lift.exists_leading
#check ZilberPink.Coordinates.WeightEstimate.Shift.finite_classes
#print axioms ZilberPink.Coordinates.WeightEstimate.Shift.finite_classes
#check ZilberPink.Coordinates.Variation.LogDisk.Lift.stable_classes
#print axioms ZilberPink.Coordinates.Variation.LogDisk.Lift.stable_classes
#check ZilberPink.Coordinates.SplitLimit.Relations.self
#print axioms ZilberPink.Coordinates.SplitLimit.Relations.self
#check ZilberPink.Coordinates.SplitLimit.Relations.opposed
#print axioms ZilberPink.Coordinates.SplitLimit.Relations.opposed
#check ZilberPink.Coordinates.SplitLimit.Relations.exists_model
#print axioms ZilberPink.Coordinates.SplitLimit.Relations.exists_model
#check ZilberPink.Coordinates.SplitLimit.GradedEnd.opposed
#print axioms ZilberPink.Coordinates.SplitLimit.GradedEnd.opposed
#check ZilberPink.Coordinates.Variation.MonodromySplit.existsUnique_filtered_comparison
#print axioms ZilberPink.Coordinates.Variation.MonodromySplit.existsUnique_filtered_comparison
#check ZilberPink.Coordinates.Variation.MonodromySplit.LieComparison.rationalFiltered
#print axioms ZilberPink.Coordinates.Variation.MonodromySplit.LieComparison.rationalFiltered
#check ZilberPink.Coordinates.Variation.MonodromySplit.finite_filtered_comparisons
#print axioms ZilberPink.Coordinates.Variation.MonodromySplit.finite_filtered_comparisons
#check ZilberPink.OrbitDescent.Spread.System.countable_classes_iff_model
#print axioms ZilberPink.OrbitDescent.Spread.System.countable_classes_iff_model
#check ZilberPink.OrbitDescent.Spread.System.model_of_moving_comparisons
#print axioms ZilberPink.OrbitDescent.Spread.System.model_of_moving_comparisons
#check ZilberPink.Fuchsian.radial_bound
#print axioms ZilberPink.Fuchsian.radial_bound
#check ZilberPink.Fuchsian.rational_of_power_bounds
#print axioms ZilberPink.Fuchsian.rational_of_power_bounds
#check ZilberPink.Fuchsian.regular_of_residues
#print axioms ZilberPink.Fuchsian.regular_of_residues
#check ZilberPink.Fuchsian.Horizontal.regular_of_logarithmicEnds
#print axioms ZilberPink.Fuchsian.Horizontal.regular_of_logarithmicEnds
#check ZilberPink.Fuchsian.exists_regular_filtered_lie_iso
#print axioms ZilberPink.Fuchsian.exists_regular_filtered_lie_iso
#check ZilberPink.Fuchsian.polynomial_germ_of_lines
#print axioms ZilberPink.Fuchsian.polynomial_germ_of_lines
#check ZilberPink.Fuchsian.rational_on_principal_open
#print axioms ZilberPink.Fuchsian.rational_on_principal_open
#check ZilberPink.Fuchsian.rational_of_line_growth
#print axioms ZilberPink.Fuchsian.rational_of_line_growth
#check ZilberPink.Fuchsian.HorizontalOn.regular
#print axioms ZilberPink.Fuchsian.HorizontalOn.regular
#check ZilberPink.Fuchsian.regularOn_of_dlog
#print axioms ZilberPink.Fuchsian.regularOn_of_dlog
#check ZilberPink.Coordinates.ProjectiveModel.PlotPrincipal.isClosed_iff_meromorphicDiskTest
#print axioms ZilberPink.Coordinates.ProjectiveModel.PlotPrincipal.isClosed_iff_meromorphicDiskTest
#check ZilberPink.Coordinates.ProjectiveModel.RegularInCharts.meromorphicCurveAt
#print axioms ZilberPink.Coordinates.ProjectiveModel.RegularInCharts.meromorphicCurveAt
#check ZilberPink.Coordinates.ProjectiveModel.isClosed_scalarGraph
#print axioms ZilberPink.Coordinates.ProjectiveModel.isClosed_scalarGraph
#check ZilberPink.Coordinates.ProjectiveModel.meromorphicEnds_of_horizontal
#print axioms ZilberPink.Coordinates.ProjectiveModel.meromorphicEnds_of_horizontal
#check ZilberPink.Coordinates.ProjectiveModel.MeromorphicEnds.rational_matrix
#print axioms ZilberPink.Coordinates.ProjectiveModel.MeromorphicEnds.rational_matrix
#check ZilberPink.Coordinates.ProjectiveModel.ScalarEquations.ratio_at
#print axioms ZilberPink.Coordinates.ProjectiveModel.ScalarEquations.ratio_at
#check ZilberPink.Coordinates.ProjectiveModel.StableOverAlgebraics.definedOverAlgebraics_of_countable_orbit
#print axioms ZilberPink.Coordinates.ProjectiveModel.StableOverAlgebraics.definedOverAlgebraics_of_countable_orbit
#check ZilberPink.Coordinates.ProjectiveModel.StableOverAlgebraics.regular_matrix_of_countable_conjugates
#print axioms ZilberPink.Coordinates.ProjectiveModel.StableOverAlgebraics.regular_matrix_of_countable_conjugates
#print ZilberPink.Coordinates.ProjectiveModel.PlotPrincipal
#print ZilberPink.Coordinates.ProjectiveModel.DiskTest
#print ZilberPink.Coordinates.WeightEstimate.Chains
#print ZilberPink.Coordinates.WeightEstimate.Chains.normSq
#print ZilberPink.Coordinates.WeightEstimate.Shift
#print ZilberPink.Coordinates.Variation.LogDisk.Lift
#check ZilberPink.Coordinates.Variation.finite_union_iff_two_tests_one
#print axioms ZilberPink.Coordinates.Variation.finite_union_iff_two_tests_one
#check ZilberPink.Coordinates.Variation.finite_union_iff_points_one
#print axioms ZilberPink.Coordinates.Variation.finite_union_iff_points_one
#check ZilberPink.Coordinates.Variation.finite_numerical_iff_curve_one
#print axioms ZilberPink.Coordinates.Variation.finite_numerical_iff_curve_one
#check ZilberPink.Coordinates.Variation.finiteOptima_iff_curve_one
#print axioms ZilberPink.Coordinates.Variation.finiteOptima_iff_curve_one
#check ZilberPink.Coordinates.Variation.finiteOptima_iff_numerical_one
#print axioms ZilberPink.Coordinates.Variation.finiteOptima_iff_numerical_one
#check ZilberPink.Coordinates.Variation.finite_union_iff_optima_of_closed_singular_one
#print axioms ZilberPink.Coordinates.Variation.finite_union_iff_optima_of_closed_singular_one
#check ZilberPink.Coordinates.Variation.isClosed_domain_fiber_one
#print axioms ZilberPink.Coordinates.Variation.isClosed_domain_fiber_one
#check ZilberPink.Coordinates.Variation.isClosed_compact_analytic_preimage_one
#print axioms ZilberPink.Coordinates.Variation.isClosed_compact_analytic_preimage_one
#check ZilberPink.Coordinates.Variation.principal_domain_preimage
#print axioms ZilberPink.Coordinates.Variation.principal_domain_preimage
#check ZilberPink.Coordinates.Variation.exists_domain_equation
#print axioms ZilberPink.Coordinates.Variation.exists_domain_equation
#check ZilberPink.Coordinates.Variation.holomorphicDisk_gradedLift
#print axioms ZilberPink.Coordinates.Variation.holomorphicDisk_gradedLift
#check ZilberPink.Coordinates.Variation.LogDisk.Lift.norm_comparison
#print axioms ZilberPink.Coordinates.Variation.LogDisk.Lift.norm_comparison
#check ZilberPink.Coordinates.Variation.genericLoops_index_le
#print axioms ZilberPink.Coordinates.Variation.genericLoops_index_le
#check ZilberPink.Coordinates.Variation.principal_monodromy
#print axioms ZilberPink.Coordinates.Variation.principal_monodromy
#check ZilberPink.Coordinates.Variation.GenericMark.geometric_of_relative
#print axioms ZilberPink.Coordinates.Variation.GenericMark.geometric_of_relative
#check ZilberPink.Coordinates.Variation.GenericMark.geometric_of_levelFour_pullback
#print axioms ZilberPink.Coordinates.Variation.GenericMark.geometric_of_levelFour_pullback
#check ZilberPink.Coordinates.Variation.GenericMark.fixed_dyadic_pullback
#print axioms ZilberPink.Coordinates.Variation.GenericMark.fixed_dyadic_pullback
#check ZilberPink.Coordinates.Variation.GenericMark.fiberTests_of_pullback
#print axioms ZilberPink.Coordinates.Variation.GenericMark.fiberTests_of_pullback
#check ZilberPink.Coordinates.WeightEstimate.Shift.string_bound
#print axioms ZilberPink.Coordinates.WeightEstimate.Shift.string_bound
#check ZilberPink.Coordinates.WeightEstimate.Shift.adjoint_flow
#print axioms ZilberPink.Coordinates.WeightEstimate.Shift.adjoint_flow
#check ZilberPink.Coordinates.WeightEstimate.Shift.norm_comparison
#print axioms ZilberPink.Coordinates.WeightEstimate.Shift.norm_comparison
#check ZilberPink.Coordinates.WeightEstimate.exists_chains
#print axioms ZilberPink.Coordinates.WeightEstimate.exists_chains
#check ZilberPink.Coordinates.ProjectiveModel.PlotPrincipal.isClosed
#print axioms ZilberPink.Coordinates.ProjectiveModel.PlotPrincipal.isClosed
#check ZilberPink.Coordinates.ProjectiveModel.CoverProjection.finite_ray
#print axioms ZilberPink.Coordinates.ProjectiveModel.CoverProjection.finite_ray
#check ZilberPink.Coordinates.exists_poly_of_radial_finite
#print axioms ZilberPink.Coordinates.exists_poly_of_radial_finite
#check ZilberPink.Coordinates.RationalGroup.mem_of_principal
#print axioms ZilberPink.Coordinates.RationalGroup.mem_of_principal
#check ZilberPink.PrincipalLevel.AtLevel.fixed
#print axioms ZilberPink.PrincipalLevel.AtLevel.fixed
#check ZilberPink.PrincipalLevel.index_levelFour
#print axioms ZilberPink.PrincipalLevel.index_levelFour
#print axioms ZilberPink.Coordinates.Radial.Family.exists_branches
#print axioms ZilberPink.Coordinates.Radial.exists_contact
#print axioms ZilberPink.Coordinates.Radial.Family.vanishes
#print axioms ZilberPink.Coordinates.Radial.Family.exists_polynomial
#print axioms ZilberPink.Coordinates.ProjectiveModel.CoverProjection.projection_equation
#print axioms ZilberPink.Coordinates.ProjectiveModel.CoverProjection.diskTest_projection
#print axioms ZilberPink.Coordinates.ProjectiveModel.PlotPrincipal.eq_univ_of_dense
#print ZilberPink.Coordinates.Variation.combinedPoints
#print ZilberPink.Coordinates.Variation.groupDrop
#print ZilberPink.Coordinates.Variation.exceptionalPoints
#print ZilberPink.Coordinates.Variation.LogDisk
#print ZilberPink.Coordinates.Variation.PacketMarkings
#print ZilberPink.Coordinates.Variation.HasHeightPackets
#print ZilberPink.DyadicOrbit.SubspaceDetection.Packet.Comparison
#print ZilberPink.DyadicOrbit.SubspaceDetection.Packet.Pair
#print ZilberPink.DyadicOrbit.SubspaceDetection.Packet.Source
#print ZilberPink.DyadicOrbit.SubspaceDetection.Packet.Target
#check ZilberPink.Coordinates.Variation.finite_union_iff_curve_one
#print axioms ZilberPink.Coordinates.Variation.finite_union_iff_curve_one
#check ZilberPink.Coordinates.Variation.finite_union_iff_curve_compact_one
#print axioms ZilberPink.Coordinates.Variation.finite_union_iff_curve_compact_one
#check ZilberPink.Coordinates.Variation.finite_union_iff_values_one
#print axioms ZilberPink.Coordinates.Variation.finite_union_iff_values_one
#check ZilberPink.Coordinates.Variation.finite_union_iff_conclusion_one
#print axioms ZilberPink.Coordinates.Variation.finite_union_iff_conclusion_one
#check ZilberPink.Coordinates.Variation.conclusion_iff_curve_optima_one
#print axioms ZilberPink.Coordinates.Variation.conclusion_iff_curve_optima_one
#check ZilberPink.Coordinates.Variation.finite_exceptional_periods_iff_curve
#print axioms ZilberPink.Coordinates.Variation.finite_exceptional_periods_iff_curve
#check ZilberPink.Coordinates.Variation.analyticPeriodClosure_of_period_le_one
#print axioms ZilberPink.Coordinates.Variation.analyticPeriodClosure_of_period_le_one
#check ZilberPink.Coordinates.Variation.singular_proper_of_period_le_one
#print axioms ZilberPink.Coordinates.Variation.singular_proper_of_period_le_one
#check ZilberPink.Coordinates.Variation.closure_eq_surjectiveCurve
#print axioms ZilberPink.Coordinates.Variation.closure_eq_surjectiveCurve
#check ZilberPink.Coordinates.Variation.eventually_regular_period_le_one
#print axioms ZilberPink.Coordinates.Variation.eventually_regular_period_le_one
#check ZilberPink.Coordinates.Variation.finite_omitted_of_period_le_one
#print axioms ZilberPink.Coordinates.Variation.finite_omitted_of_period_le_one
#check ZilberPink.Coordinates.Variation.period_surjectiveCurve_full
#print axioms ZilberPink.Coordinates.Variation.period_surjectiveCurve_full
#check ZilberPink.Coordinates.Variation.analytic_curve_closure
#print axioms ZilberPink.Coordinates.Variation.analytic_curve_closure
#check ZilberPink.Coordinates.Variation.finite_curve_preimage
#print axioms ZilberPink.Coordinates.Variation.finite_curve_preimage
#check ZilberPink.Coordinates.Variation.finite_curve_fiber
#print axioms ZilberPink.Coordinates.Variation.finite_curve_fiber
#check ZilberPink.Coordinates.Variation.holomorphicDisk_logFrame
#print axioms ZilberPink.Coordinates.Variation.holomorphicDisk_logFrame
#check ZilberPink.Coordinates.Variation.LogDisk.of_approach
#print axioms ZilberPink.Coordinates.Variation.LogDisk.of_approach
#check ZilberPink.Coordinates.Variation.HasHeightPackets.polynomial
#print axioms ZilberPink.Coordinates.Variation.HasHeightPackets.polynomial
#check ZilberPink.DyadicOrbit.SubspaceDetection.Packet.raised_detection
#print axioms ZilberPink.DyadicOrbit.SubspaceDetection.Packet.raised_detection
#check ZilberPink.DyadicOrbit.SubspaceDetection.Packet.not_pair_of_obstruction
#print axioms ZilberPink.DyadicOrbit.SubspaceDetection.Packet.not_pair_of_obstruction
#check ZilberPink.DyadicOrbit.SubspaceDetection.Packet.Comparison.markers
#print axioms ZilberPink.DyadicOrbit.SubspaceDetection.Packet.Comparison.markers
#check ZilberPink.DyadicOrbit.Readings.Ambiguity.conditional_le
#print axioms ZilberPink.DyadicOrbit.Readings.Ambiguity.conditional_le
#check ZilberPink.DyadicOrbit.Readings.Scalar.loss_initial
#print axioms ZilberPink.DyadicOrbit.Readings.Scalar.loss_initial
#check ZilberPink.Coordinates.Variation.locus_combined_one
#print axioms ZilberPink.Coordinates.Variation.locus_combined_one
#check ZilberPink.Coordinates.Variation.dimPointLie_eq_of_chosen
#print axioms ZilberPink.Coordinates.Variation.dimPointLie_eq_of_chosen
#check ZilberPink.Coordinates.Variation.pointOrbitRank_eq_of_chosen
#print axioms ZilberPink.Coordinates.Variation.pointOrbitRank_eq_of_chosen
#check ZilberPink.Coordinates.Variation.maximal_combined_one
#print axioms ZilberPink.Coordinates.Variation.maximal_combined_one
#check ZilberPink.Coordinates.Variation.LogDisk.rational_entries
#print axioms ZilberPink.Coordinates.Variation.LogDisk.rational_entries
#print axioms ZilberPink.Coordinates.Variation.finite_curve_omitted
#print axioms ZilberPink.Coordinates.ProjectiveModel.CurveProjection.finite_disk_cover
#print axioms ZilberPink.Coordinates.HodgeMinors.flag_extension
#print axioms ZilberPink.Coordinates.HodgeMinors.exists_nilpotent_log
#print axioms ZilberPink.Coordinates.HodgeMinors.Halfplane.extension
#print axioms ZilberPink.DyadicOrbit.Readings.matches_of_injOn
#print axioms ZilberPink.DyadicOrbit.Readings.small_eq_singleton
#print axioms ZilberPink.DyadicOrbit.Readings.splitBand_of_characters
#print axioms ZilberPink.DyadicOrbit.Readings.Scalar.low_ker
#print axioms ZilberPink.DyadicOrbit.Readings.Scalar.read_high
#print axioms ZilberPink.DyadicOrbit.Readings.Scalar.quotient_const
#print axioms ZilberPink.DyadicOrbit.SubspaceDetection.Unread.exists_split
#print axioms ZilberPink.DyadicOrbit.SubspaceDetection.Similar.entropy
#print axioms ZilberPink.DyadicOrbit.SubspaceDetection.ReadingTest.of_entropy
#print axioms ZilberPink.DyadicOrbit.SubspaceDetection.ReadingComparison.markers
#print axioms ZilberPink.DyadicOrbit.SubspaceDetection.raised_detection_of_readings
#print ZilberPink.Coordinates.ModelObj.ComparedPowers
#print ZilberPink.Coordinates.Variation.MeasuredPatches
#print ZilberPink.Coordinates.Variation.HasHeightComparison
#print ZilberPink.Coordinates.Variation.ComparedMarkings
#print ZilberPink.Coordinates.Variation.HasHeightDetection
#print ZilberPink.Coordinates.Variation.DetectedMarkings
#print ZilberPink.Coordinates.Variation.GenericMark
#print ZilberPink.Coordinates.Variation.GenericMark.FiberTests
#print ZilberPink.Coordinates.Tensor.LineComparison
#print ZilberPink.Coordinates.Tensor.LineDetector.IsHodge
#print ZilberPink.Coordinates.Tensor.LineDetector.IsStable
#print ZilberPink.DyadicOrbit.SubspaceDetection.MarkerComparison
#print ZilberPink.DyadicOrbit.MatrixRows.EquationsAgree
#print ZilberPink.DyadicOrbit.MatrixRows.BoundedRows
#check ZilberPink.Coordinates.atypicalLocus_of_comparedLoops
#print axioms ZilberPink.Coordinates.atypicalLocus_of_comparedLoops
#check ZilberPink.Coordinates.arithmeticFiniteness_of_comparedLoops
#print axioms ZilberPink.Coordinates.arithmeticFiniteness_of_comparedLoops
#check ZilberPink.Coordinates.ModelObj.ComparedPowers.measured
#print axioms ZilberPink.Coordinates.ModelObj.ComparedPowers.measured
#check ZilberPink.Coordinates.Variation.HasHeightComparison.polynomial
#print axioms ZilberPink.Coordinates.Variation.HasHeightComparison.polynomial
#check ZilberPink.Coordinates.Variation.HasHeightDetection.polynomial
#print axioms ZilberPink.Coordinates.Variation.HasHeightDetection.polynomial
#check ZilberPink.Coordinates.Variation.GenericMark.FiberTests.comparison
#print axioms ZilberPink.Coordinates.Variation.GenericMark.FiberTests.comparison
#check ZilberPink.Coordinates.Variation.GenericMark.isHodge_iff_near
#print axioms ZilberPink.Coordinates.Variation.GenericMark.isHodge_iff_near
#check ZilberPink.Coordinates.Variation.exists_regular_genericMark
#print axioms ZilberPink.Coordinates.Variation.exists_regular_genericMark
#check ZilberPink.Coordinates.Tensor.LineComparison.contained
#print axioms ZilberPink.Coordinates.Tensor.LineComparison.contained
#check ZilberPink.Coordinates.Tensor.LineComparison.agree
#print axioms ZilberPink.Coordinates.Tensor.LineComparison.agree
#check ZilberPink.Coordinates.Tensor.exists_hull_detector
#print axioms ZilberPink.Coordinates.Tensor.exists_hull_detector
#check ZilberPink.Coordinates.Tensor.LineDetector.isStable_iff
#print axioms ZilberPink.Coordinates.Tensor.LineDetector.isStable_iff
#check ZilberPink.Coordinates.Tensor.LineDetector.isHodge_iff
#print axioms ZilberPink.Coordinates.Tensor.LineDetector.isHodge_iff
#check ZilberPink.Coordinates.Tensor.shortAction_of_boundedRows
#print axioms ZilberPink.Coordinates.Tensor.shortAction_of_boundedRows
#check ZilberPink.Coordinates.Tensor.basisHeight_of_short_action
#print axioms ZilberPink.Coordinates.Tensor.basisHeight_of_short_action
#check ZilberPink.Coordinates.Variation.height_of_boundedRows
#print axioms ZilberPink.Coordinates.Variation.height_of_boundedRows
#check ZilberPink.Coordinates.Tensor.HasShortAction.hodge_kernel
#print axioms ZilberPink.Coordinates.Tensor.HasShortAction.hodge_kernel
#check ZilberPink.padic_complex_embedding
#print axioms ZilberPink.padic_complex_embedding
#check ZilberPink.DyadicOrbit.MatrixRows.rows_inComplex
#print axioms ZilberPink.DyadicOrbit.MatrixRows.rows_inComplex
#check ZilberPink.Coordinates.PuncturedLine.exists_simultaneous_max
#print axioms ZilberPink.Coordinates.PuncturedLine.exists_simultaneous_max
#check ZilberPink.Coordinates.PuncturedLine.HorizontalDisk.exists_limiting_frame
#print axioms ZilberPink.Coordinates.PuncturedLine.HorizontalDisk.exists_limiting_frame
#check ZilberPink.Coordinates.PuncturedLine.HorizontalDisk.extension
#print axioms ZilberPink.Coordinates.PuncturedLine.HorizontalDisk.extension
#check ZilberPink.Coordinates.Variation.holomorphicDisk_extension
#print axioms ZilberPink.Coordinates.Variation.holomorphicDisk_extension
#check ZilberPink.Coordinates.Variation.hodgePeriod_power_lift
#print axioms ZilberPink.Coordinates.Variation.hodgePeriod_power_lift
#check ZilberPink.Coordinates.Variation.hodgePeriod_extension
#print axioms ZilberPink.Coordinates.Variation.hodgePeriod_extension
#check ZilberPink.Coordinates.DiskMetric.exists_disk_bound
#print axioms ZilberPink.Coordinates.DiskMetric.exists_disk_bound
#check ZilberPink.Coordinates.Variation.finiteOrder_of_cluster_polarizedPeriod
#print axioms ZilberPink.Coordinates.Variation.finiteOrder_of_cluster_polarizedPeriod
#check ZilberPink.Coordinates.Variation.finiteOrder_of_cluster_hodgePeriod
#print axioms ZilberPink.Coordinates.Variation.finiteOrder_of_cluster_hodgePeriod
#print axioms ZilberPink.Coordinates.Variation.escape_of_infiniteOrder
#print axioms ZilberPink.Coordinates.Variation.hodgePeriod_extension_of_cluster
#print axioms ZilberPink.Coordinates.WeightDescent.opposed_on_quotient
#print axioms ZilberPink.Coordinates.WeightDescent.Model.finite_approximate
#print axioms ZilberPink.Coordinates.Tensor.finite_weight_sector
#print axioms ZilberPink.Coordinates.Variation.LogFrameAt.WeightModel.finite_balanced
#print axioms ZilberPink.Coordinates.Variation.LogFrameAt.WeightData.rescalingBounds_of_grading
#print axioms ZilberPink.Coordinates.Variation.closedTransported_of_rescaled_weights
#print axioms ZilberPink.Coordinates.Variation.boundedComponents_of_weightModels
#print axioms ZilberPink.DyadicOrbit.MatrixRows.index_coefficients
#print axioms ZilberPink.DyadicOrbit.MatrixRows.index_and_shift_of_detection
#print axioms ZilberPink.DyadicOrbit.MatrixRows.restrictionBasis_apply
#print axioms ZilberPink.DyadicOrbit.MatrixRows.test_equations
#print axioms ZilberPink.DyadicOrbit.MatrixRows.FieldEquationsAgree.integral
#print axioms ZilberPink.DyadicOrbit.MatrixRows.boundedRows_of_detection
#print axioms ZilberPink.DyadicOrbit.MatrixRows.polynomial_rows_of_detection
#print axioms ZilberPink.DyadicOrbit.MatrixRows.uniform_index_and_basis
#print axioms ZilberPink.DyadicOrbit.MatrixRows.uniform_rows_of_alphabet
#print axioms ZilberPink.Coordinates.Variation.FullMonodromyLie.equationsAgree_of_relIndex
#print axioms ZilberPink.Coordinates.Variation.uniform_generic_rows_of_loops
#print axioms ZilberPink.DyadicOrbit.SubspaceDetection.LastDepth.stable_iff
#print axioms ZilberPink.DyadicOrbit.SubspaceDetection.LastDepth.exposed
#print axioms ZilberPink.DyadicOrbit.SubspaceDetection.orbit_bound
#print axioms ZilberPink.DyadicOrbit.SubspaceDetection.character_band_iff
#print axioms ZilberPink.DyadicOrbit.SubspaceDetection.obstruction_of_failure
#print axioms ZilberPink.DyadicOrbit.SubspaceDetection.MarkerComparison.clog_detection
#print axioms ZilberPink.DyadicOrbit.SubspaceDetection.raised_detection_of_markers
#print axioms ZilberPink.DyadicOrbit.MatrixRows.polynomial_rows_of_markers
#print axioms ZilberPink.DyadicOrbit.MatrixRows.obstruction_of_large_rows
#print ZilberPink.Coordinates.AdjointPowerRealizations
#print ZilberPink.Coordinates.FullLiePowerRealizations
#print ZilberPink.Coordinates.MeasuredMovingRealizations
#print ZilberPink.Coordinates.ModelObj.MeasuredPowers
#print ZilberPink.Coordinates.ModelObj.OrdinaryPowerFinite
#print ZilberPink.Coordinates.Variation.MeasurementEstimates
#print ZilberPink.Coordinates.Variation.ArithmeticPatch.Representative.HasMeasurements
#print ZilberPink.Coordinates.Variation.ArithmeticPatch.Representative.MeasuredTest
#print ZilberPink.Coordinates.Jets.HasMeasuredBands
#print ZilberPink.Coordinates.Jets.QuotientGauge
#print ZilberPink.Coordinates.ProjectiveModel.RegularInCharts.LiftsDimensions
#print ZilberPink.Coordinates.Variation.ArithmeticOptimaFinite
#print ZilberPink.Coordinates.Variation.ArithmeticOptimaDescend
#print ZilberPink.DyadicOrbit.ShortRows.InvariantDetection
#check ZilberPink.finiteUnion_iff_maximal
#print axioms ZilberPink.finiteUnion_iff_maximal
#check ZilberPink.Coordinates.ArithmeticFiniteness.atypicalLocus
#print axioms ZilberPink.Coordinates.ArithmeticFiniteness.atypicalLocus
#check ZilberPink.Coordinates.Variation.finiteUnion_small
#print axioms ZilberPink.Coordinates.Variation.finiteUnion_small
#check ZilberPink.Coordinates.Variation.finiteUnion_compact_full
#print axioms ZilberPink.Coordinates.Variation.finiteUnion_compact_full
#check ZilberPink.Coordinates.atypicalLocus_of_adjointPowers
#print axioms ZilberPink.Coordinates.atypicalLocus_of_adjointPowers
#check ZilberPink.Coordinates.atypicalLocus_of_measuredLoops
#print axioms ZilberPink.Coordinates.atypicalLocus_of_measuredLoops
#check ZilberPink.Coordinates.arithmeticFiniteness_of_adjointPowers
#print axioms ZilberPink.Coordinates.arithmeticFiniteness_of_adjointPowers
#check ZilberPink.Coordinates.arithmeticFiniteness_of_loopPowers
#print axioms ZilberPink.Coordinates.arithmeticFiniteness_of_loopPowers
#check ZilberPink.Coordinates.arithmeticFiniteness_of_measuredLoops
#print axioms ZilberPink.Coordinates.arithmeticFiniteness_of_measuredLoops
#check ZilberPink.Coordinates.arithmeticFiniteness_of_measuredMoving
#print axioms ZilberPink.Coordinates.arithmeticFiniteness_of_measuredMoving
#check ZilberPink.Coordinates.arithmeticFiniteness_of_measurements
#print axioms ZilberPink.Coordinates.arithmeticFiniteness_of_measurements
#check ZilberPink.Coordinates.ModelObj.arithmeticJointFinite_iff_powers
#print axioms ZilberPink.Coordinates.ModelObj.arithmeticJointFinite_iff_powers
#check ZilberPink.Coordinates.ModelObj.ordinaryPowerFinite_iff_complex
#print axioms ZilberPink.Coordinates.ModelObj.ordinaryPowerFinite_iff_complex
#check ZilberPink.Coordinates.ModelObj.ordinaryPowerFinite_iff_moving
#print axioms ZilberPink.Coordinates.ModelObj.ordinaryPowerFinite_iff_moving
#check ZilberPink.Coordinates.ModelObj.MeasuredPowers.descend
#print axioms ZilberPink.Coordinates.ModelObj.MeasuredPowers.descend
#check ZilberPink.Coordinates.fullLieArithmetic_iff_powers
#print axioms ZilberPink.Coordinates.fullLieArithmetic_iff_powers
#check ZilberPink.Coordinates.fullLieArithmeticOn_iff_finiteOptima_of_powers
#print axioms ZilberPink.Coordinates.fullLieArithmeticOn_iff_finiteOptima_of_powers
#check ZilberPink.Coordinates.ProjectiveModel.RegularInCharts.exists_large_inverse_image
#print axioms ZilberPink.Coordinates.ProjectiveModel.RegularInCharts.exists_large_inverse_image
#check ZilberPink.Coordinates.ProjectiveModel.RegularInCharts.generic_relative_dim
#print axioms ZilberPink.Coordinates.ProjectiveModel.RegularInCharts.generic_relative_dim
#check ZilberPink.Coordinates.ProjectiveModel.RegularInCharts.exceptional_lt
#print axioms ZilberPink.Coordinates.ProjectiveModel.RegularInCharts.exceptional_lt
#check ZilberPink.Coordinates.ProjectiveModel.RegularInCharts.exceptional_defined
#print axioms ZilberPink.Coordinates.ProjectiveModel.RegularInCharts.exceptional_defined
#check ZilberPink.Coordinates.Variation.FiniteOptima.regular_pullback
#print axioms ZilberPink.Coordinates.Variation.FiniteOptima.regular_pullback
#check ZilberPink.Coordinates.Variation.ArithmeticOptimaFinite.pullback
#print axioms ZilberPink.Coordinates.Variation.ArithmeticOptimaFinite.pullback
#check ZilberPink.Coordinates.Variation.ArithmeticOptimaDescend.pullback
#print axioms ZilberPink.Coordinates.Variation.ArithmeticOptimaDescend.pullback
#check ZilberPink.Coordinates.Tensor.weilLength_comparison
#print axioms ZilberPink.Coordinates.Tensor.weilLength_comparison
#check ZilberPink.Coordinates.Jets.exists_quotientGauge
#print axioms ZilberPink.Coordinates.Jets.exists_quotientGauge
#check ZilberPink.Coordinates.Jets.QuotientGauge.norm_eq
#print axioms ZilberPink.Coordinates.Jets.QuotientGauge.norm_eq
#check ZilberPink.Coordinates.Jets.QuotientGauge.bounds
#print axioms ZilberPink.Coordinates.Jets.QuotientGauge.bounds
#print axioms ZilberPink.Coordinates.Variation.sector_gauge
#print axioms ZilberPink.Coordinates.Jets.HasMeasuredBands.linearBound
#print axioms ZilberPink.Coordinates.Variation.ArithmeticPatch.Representative.jetBounds_of_measurements
#print axioms ZilberPink.Coordinates.Variation.MeasurementEstimates.jetEstimates
#print axioms ZilberPink.Coordinates.Variation.ConstantFiberPeriods.hodgeConclusion_iff_slice
#print axioms ZilberPink.Coordinates.ProjectiveModel.IrreducibleProjection.special_eq
#print axioms ZilberPink.Coordinates.ProjectiveModel.RegularInCharts.imageClosure_classical
#print axioms ZilberPink.Coordinates.Variation.domainGeometry_iff_pullback
#print axioms ZilberPink.Coordinates.Variation.domainGeometry_of_pullback_extension
#print axioms ZilberPink.Coordinates.Variation.closure_attained_regular_of_analytic
#print axioms ZilberPink.Coordinates.Variation.domainSingular_preimage_ne_univ_of_analytic
#print axioms ZilberPink.Coordinates.Variation.domainGeometry_iff_boundary
#print axioms ZilberPink.Coordinates.Variation.DetectorBranches.domainGeometry
#print axioms ZilberPink.Coordinates.Variation.ExtendsFlagsAt.invariantTensorFrame
#print axioms ZilberPink.Coordinates.Variation.invariantTensorFrameAt_of_nilpotent
#print axioms ZilberPink.Coordinates.Tensor.fixed_exp_of_finite_powers
#print axioms ZilberPink.Coordinates.Variation.isClosed_orbitLocus_of_tensorBranches
#print axioms ZilberPink.Coordinates.Variation.analyticPeriodClosure_of_compactLifts
#print axioms ZilberPink.Coordinates.Variation.analyticPeriodClosure_of_proper
#print axioms ZilberPink.Coordinates.Variation.domainGeometry_of_proper_of_compact_singular
#print axioms ZilberPink.Coordinates.Variation.dense_regular_domainPeriodImage_of_closed
#print axioms ZilberPink.Coordinates.Variation.pullback_period_dimension_of_closed
#print axioms ZilberPink.DyadicOrbit.clear_operator
#print axioms ZilberPink.DyadicOrbit.Action.uniform_index
#print axioms ZilberPink.Coordinates.Variation.FullMonodromyLie.polynomial_dyadic_index
#print axioms ZilberPink.Coordinates.Variation.FullMonodromyLie.index_of_extension
#print axioms ZilberPink.Coordinates.Variation.FullMonodromyLie.index_of_kernel
#print axioms ZilberPink.Coordinates.Variation.FullMonodromyLie.subpower_shift
#print axioms ZilberPink.DyadicOrbit.MatrixRows.closedGroup_mark
#print axioms ZilberPink.DyadicOrbit.Action.OriginalBounds.weight_add_log_index
#print axioms ZilberPink.DyadicOrbit.log_volume_le
#print axioms ZilberPink.Coordinates.Jets.independent_integral
#print axioms ZilberPink.DyadicOrbit.MatrixRows.linearBound_of_shifted_packets
#print axioms ZilberPink.DyadicOrbit.ShortRows.Frame.adapted
#print axioms ZilberPink.DyadicOrbit.ShortRows.Candidate.long_characters
#print axioms ZilberPink.DyadicOrbit.ShortRows.InvariantDetection.orbit_estimate
#print axioms ZilberPink.DyadicOrbit.ShortRows.OrbitBasis.fraction_field
#print axioms ZilberPink.DyadicOrbit.ShortRows.DetectionAtRaisedScales.polynomial_estimate
#print axioms ZilberPink.DyadicOrbit.ShortRows.InvariantDetection.vanishing_shift
#print axioms ZilberPink.DyadicOrbit.ShortRows.detection_of_generated
#print axioms ZilberPink.DyadicOrbit.ShortRows.DenseWords.generated
#print axioms ZilberPink.DyadicOrbit.ShortRows.raised_detection_of_generated
#print axioms ZilberPink.Coordinates.ProjectiveModel.exists_boundary_cover_of_crossings
#print axioms ZilberPink.Coordinates.ProjectiveModel.hasCrossingCharts_curve
#print axioms ZilberPink.Coordinates.ProjectiveModel.BoundaryChart.sectorDecay
#print axioms ZilberPink.Coordinates.ProjectiveModel.exists_sector_samples
#print axioms ZilberPink.Coordinates.Variation.exists_bounded_path_samples
#print axioms ZilberPink.Coordinates.Variation.hasSectorGerms_of_strips
#print axioms ZilberPink.Coordinates.Jets.finrank_integralPolynomials
#print axioms ZilberPink.Coordinates.Jets.exists_integral_basis
#print axioms ZilberPink.Coordinates.Jets.mem_integralPolynomials_iff
#print axioms ZilberPink.Coordinates.Jets.log_volume_le
#print axioms ZilberPink.Coordinates.Jets.dormant_eq_of_step_eq
#print axioms ZilberPink.Coordinates.Jets.dormant_eq_exp_eigenspaces
#print axioms ZilberPink.Coordinates.Jets.firstPiece_total
#print axioms ZilberPink.Coordinates.Jets.firstPiece_independent
#print axioms ZilberPink.Coordinates.Jets.polynomialConjugation_integral
#print axioms ZilberPink.Coordinates.Jets.polynomialConjugation_opposite
#print axioms ZilberPink.Coordinates.LogPolynomial.coefficients_zero
#print axioms ZilberPink.Coordinates.LogPolynomial.Growth.of_log
#print axioms ZilberPink.Coordinates.Variation.LogFrameAt.boundedWitness_of_anisotropic
#print axioms ZilberPink.Coordinates.Variation.LogFrameAt.exists_fixed_of_exponential
#print axioms ZilberPink.Coordinates.Variation.finite_orbitLocus_curve_of_logWitnesses
#print axioms ZilberPink.Coordinates.Variation.closedTransported_of_logWitnesses
#print ZilberPink.Coordinates.FullLieRepresentability
#print ZilberPink.Coordinates.FullLieArithmeticOn
#print ZilberPink.Coordinates.CompactJetEstimates
#print ZilberPink.Coordinates.Variation.JetEstimates
#print ZilberPink.Coordinates.Variation.ArithmeticPatch.HasSmallSections
#print ZilberPink.Coordinates.Variation.ArithmeticPatch.HasJetBounds
#print ZilberPink.Coordinates.Jets.LinearBound
#print ZilberPink.Coordinates.Jets.BandBounds
#print ZilberPink.Coordinates.Variation.ArithmeticPatch.Representative.RankBound
#check ZilberPink.Coordinates.arithmeticFiniteness_of_representability
#print axioms ZilberPink.Coordinates.arithmeticFiniteness_of_representability
#check ZilberPink.Coordinates.fullLieArithmetic_iff_representability
#print axioms ZilberPink.Coordinates.fullLieArithmetic_iff_representability
#check ZilberPink.Coordinates.fullLieArithmeticOn_iff_finiteOptima
#print axioms ZilberPink.Coordinates.fullLieArithmeticOn_iff_finiteOptima
#check ZilberPink.Coordinates.CompactJetEstimates.domainConclusion
#print axioms ZilberPink.Coordinates.CompactJetEstimates.domainConclusion
#check ZilberPink.Coordinates.CompactJetEstimates.finiteOptima
#print axioms ZilberPink.Coordinates.CompactJetEstimates.finiteOptima
#check ZilberPink.Coordinates.CompactFullLieEstimates.domainConclusion
#print axioms ZilberPink.Coordinates.CompactFullLieEstimates.domainConclusion
#check ZilberPink.Coordinates.Variation.HasDisplacedPatches.descent
#print axioms ZilberPink.Coordinates.Variation.HasDisplacedPatches.descent
#check ZilberPink.Coordinates.Variation.HasDisplacedPatches.finite_iff_polynomial
#print axioms ZilberPink.Coordinates.Variation.HasDisplacedPatches.finite_iff_polynomial
#check ZilberPink.Coordinates.Variation.hasIntrinsicEstimate_iff_polynomial
#print axioms ZilberPink.Coordinates.Variation.hasIntrinsicEstimate_iff_polynomial
#check ZilberPink.Coordinates.AlgebraicSlope.not_hasDisplacedPatches
#print axioms ZilberPink.Coordinates.AlgebraicSlope.not_hasDisplacedPatches
#check ZilberPink.Coordinates.Tensor.exists_pointGroup_log
#print axioms ZilberPink.Coordinates.Tensor.exists_pointGroup_log
#check ZilberPink.Coordinates.Jets.BandBounds.weight_add_index
#print axioms ZilberPink.Coordinates.Jets.BandBounds.weight_add_index
#check ZilberPink.Coordinates.Jets.exists_jet_test
#print axioms ZilberPink.Coordinates.Jets.exists_jet_test
#check ZilberPink.Coordinates.Jets.weight_bound
#print axioms ZilberPink.Coordinates.Jets.weight_bound
#check ZilberPink.Coordinates.Jets.vanishing_iff_lines
#print axioms ZilberPink.Coordinates.Jets.vanishing_iff_lines
#check ZilberPink.Coordinates.Jets.box_le_finrank_groupPolynomials
#print axioms ZilberPink.Coordinates.Jets.box_le_finrank_groupPolynomials
#check ZilberPink.Coordinates.Variation.ArithmeticPatch.exists_affineInput
#print axioms ZilberPink.Coordinates.Variation.ArithmeticPatch.exists_affineInput
#check ZilberPink.Coordinates.Variation.ArithmeticPatch.exists_representative
#print axioms ZilberPink.Coordinates.Variation.ArithmeticPatch.exists_representative
#check ZilberPink.Coordinates.Variation.ArithmeticPatch.containment_of_lowSection
#print axioms ZilberPink.Coordinates.Variation.ArithmeticPatch.containment_of_lowSection
#check ZilberPink.Coordinates.Variation.ArithmeticPatch.lowDetectorSection_of_small
#print axioms ZilberPink.Coordinates.Variation.ArithmeticPatch.lowDetectorSection_of_small
#check ZilberPink.Coordinates.Variation.ArithmeticPatch.Representative.chart_rank
#print axioms ZilberPink.Coordinates.Variation.ArithmeticPatch.Representative.chart_rank
#check ZilberPink.Coordinates.Variation.ArithmeticPatch.Representative.rankBound_iff_displacedLie
#print axioms ZilberPink.Coordinates.Variation.ArithmeticPatch.Representative.rankBound_iff_displacedLie
#check ZilberPink.Coordinates.Variation.ArithmeticPatch.Representative.germGroup_eq
#print axioms ZilberPink.Coordinates.Variation.ArithmeticPatch.Representative.germGroup_eq
#check ZilberPink.Coordinates.Variation.ArithmeticPatch.Representative.rank_of_jetBounds
#print axioms ZilberPink.Coordinates.Variation.ArithmeticPatch.Representative.rank_of_jetBounds
#check ZilberPink.Precision.Locus.MaximalSystem.exists_gap_graph_of_close
#print axioms ZilberPink.Precision.Locus.MaximalSystem.exists_gap_graph_of_close
#check ZilberPink.Precision.exists_gap_representative
#print axioms ZilberPink.Precision.exists_gap_representative
#check ZilberPink.Precision.exists_residue_prime
#print axioms ZilberPink.Precision.exists_residue_prime
#check ZilberPink.Precision.Gap.rational_lift
#print axioms ZilberPink.Precision.Gap.rational_lift
#check ZilberPink.Coordinates.Variation.near_intrinsicHeight_marked
#print axioms ZilberPink.Coordinates.Variation.near_intrinsicHeight_marked
#check ZilberPink.Coordinates.Variation.finite_iff_bounded_intrinsicHeight
#print axioms ZilberPink.Coordinates.Variation.finite_iff_bounded_intrinsicHeight
#check ZilberPink.Coordinates.Variation.subpower_intrinsicHeight_of_lie_span
#print axioms ZilberPink.Coordinates.Variation.subpower_intrinsicHeight_of_lie_span
#print ZilberPink.Trace.Markings.RectangleHypothesis
#print ZilberPink.Coordinates.ProjectiveModel.SurjectiveCurve.FieldData
#print ZilberPink.Coordinates.AnalyticSteps
#print ZilberPink.Coordinates.ProjectiveModel.SeparatedTests
#check ZilberPink.Coordinates.Variation.squareSpan_smooth
#print axioms ZilberPink.Coordinates.Variation.squareSpan_smooth
#check ZilberPink.Coordinates.Variation.exists_integral_pointed_system
#print axioms ZilberPink.Coordinates.Variation.exists_integral_pointed_system
#check ZilberPink.Coordinates.Variation.SquareSpan.exists_rectangle_criterion
#print axioms ZilberPink.Coordinates.Variation.SquareSpan.exists_rectangle_criterion
#check ZilberPink.Trace.Markings.finite_orbit_iff_fixed_of_gram
#print axioms ZilberPink.Trace.Markings.finite_orbit_iff_fixed_of_gram
#check ZilberPink.Trace.Markings.rectangles_iff_orbit_of_frequently_mem
#print axioms ZilberPink.Trace.Markings.rectangles_iff_orbit_of_frequently_mem
#check ZilberPink.Coordinates.ModelObj.finite_moving_tests
#print axioms ZilberPink.Coordinates.ModelObj.finite_moving_tests
#check ZilberPink.Coordinates.ProjectiveModel.exists_surjective_curve
#print axioms ZilberPink.Coordinates.ProjectiveModel.exists_surjective_curve
#check ZilberPink.Coordinates.ProjectiveModel.StableOverAlgebraics.exists_arithmetic_line
#print axioms ZilberPink.Coordinates.ProjectiveModel.StableOverAlgebraics.exists_arithmetic_line
#check ZilberPink.Coordinates.DirectImage.Charts.push
#print axioms ZilberPink.Coordinates.DirectImage.Charts.push
#check ZilberPink.Coordinates.DirectImage.Charts.transport
#print axioms ZilberPink.Coordinates.DirectImage.Charts.transport
#check ZilberPink.Coordinates.ProjectiveModel.LineRestriction.finite_orbit
#print axioms ZilberPink.Coordinates.ProjectiveModel.LineRestriction.finite_orbit
#check ZilberPink.Coordinates.ProjectiveModel.LineRestriction.adjointExtension
#print axioms ZilberPink.Coordinates.ProjectiveModel.LineRestriction.adjointExtension
#check ZilberPink.Coordinates.Variation.MonodromySplit.filtered_descent
#print axioms ZilberPink.Coordinates.Variation.MonodromySplit.filtered_descent
#check ZilberPink.Coordinates.ProjectiveModel.BaseLocus.dominatedBy
#print axioms ZilberPink.Coordinates.ProjectiveModel.BaseLocus.dominatedBy
#check ZilberPink.Coordinates.Variation.ArithmeticPatch.exists_horizontal_samples
#print axioms ZilberPink.Coordinates.Variation.ArithmeticPatch.exists_horizontal_samples
#check ZilberPink.Precision.Locus.MaximalSystem.exists_low_projection
#print axioms ZilberPink.Precision.Locus.MaximalSystem.exists_low_projection
#check ZilberPink.Precision.Locus.MaximalSystem.exists_separated_lift
#print axioms ZilberPink.Precision.Locus.MaximalSystem.exists_separated_lift
#check ZilberPink.Coordinates.ProjectiveModel.StableOverAlgebraics.exists_separated_tests
#print axioms ZilberPink.Coordinates.ProjectiveModel.StableOverAlgebraics.exists_separated_tests
#check ZilberPink.Coordinates.ProjectiveModel.StableOverAlgebraics.exists_convergent_samples
#print axioms ZilberPink.Coordinates.ProjectiveModel.StableOverAlgebraics.exists_convergent_samples

#check ZilberPink.PathCover.isCoveringMap
#check ZilberPink.PathCover.simplyConnected
#check ZilberPink.PathCover.existsUnique_deck
#check ZilberPink.PathCover.puncturedCover
#check ZilberPink.PathCover.punctured_rightDeck
#check ZilberPink.PathCover.punctured_monodromy
#check ZilberPink.PathCover.short_traces
#check ZilberPink.PathCover.finite_characters
#check ZilberPink.PathCover.rebase_compactEnergy
#check ZilberPink.PathCover.rebase_wholeValues
#check ZilberPink.Coordinates.Variation.loopMatrices_range
#check ZilberPink.Coordinates.Variation.loopMatrices_integral_trace
#check ZilberPink.Coordinates.AffineLine.finiteEnd_quasiUnipotent
#check ZilberPink.Coordinates.Variation.holomorphicDisk_quasiUnipotent
#check ZilberPink.Coordinates.Variation.holomorphicDisk_based_quasiUnipotent
#check ZilberPink.Coordinates.ProjectiveModel.exists_finite_covering_projection
#check ZilberPink.PathCover.surjective_of_polynomial
#check ZilberPink.Coordinates.ProjectiveModel.open_fundamental_surjective
#check ZilberPink.Coordinates.ProjectiveModel.fundamental_fg
#check ZilberPink.Coordinates.ProjectiveModel.finite_VHS_characters
#check ZilberPink.Coordinates.ProjectiveModel.finite_rational_systems
#check ZilberPink.Coordinates.ProjectiveModel.finite_full_variations
#check ZilberPink.Coordinates.ModelObj.arithmeticJointFinite_iff_of_pointedCharacter
#check ZilberPink.Coordinates.ModelObj.arithmeticListFinite_iff_of_pointedCharacter
#check ZilberPink.Coordinates.ModelObj.finite_joint_tests
#check ZilberPink.Coordinates.TraceBound.uniform_trace
#check ZilberPink.Coordinates.TraceBound.finite_characters
#check ZilberPink.Coordinates.TraceBound.finite_systems
#check ZilberPink.Coordinates.TraceBound.finite_full_variations
#check ZilberPink.Coordinates.AffineLine.finite_rational_systems
#check ZilberPink.Coordinates.FixedPart.uniform_goodPencil
#check ZilberPink.Energy.Cut.PuncturedLine.finite_energy
#check ZilberPink.Coordinates.AffineLine.whole_energy_nonempty
#check ZilberPink.Coordinates.AffineLine.whole_zero_iff_period
#check ZilberPink.Coordinates.AffineLine.whole_period_gap
#check ZilberPink.Energy.Cut.PuncturedLine.whole_unique
#check ZilberPink.Energy.Cut.PuncturedLine.whole_finite_orbit_iff
#check ZilberPink.Coordinates.AffineLine.exists_lipschitz_motion
#check ZilberPink.Energy.Cut.MarkedMotion.compare
#check ZilberPink.Energy.Cut.MarkedMap.total_in_reference
#check ZilberPink.Energy.Cut.norm_log_derivative_of_motion
#check ZilberPink.Energy.PlaneAtlas.exists_flux_of_variation_limit
#check ZilberPink.Energy.PathDisks.chain_on_covering
#check ZilberPink.Energy.PathDisks.endpoint_eq
#check ZilberPink.Energy.Cut.PuncturedLine.count_lowFiber
#check ZilberPink.Coordinates.Variation.ArithmeticPatch.ordinaryLieAt_center
#check ZilberPink.Coordinates.Variation.optimum_defined_of_comparisonRank
#check ZilberPink.Coordinates.Variation.FrameChart.germLieBound_iff_prime
#check ZilberPink.Coordinates.Variation.AffineInput.precision
#check ZilberPink.Coordinates.Variation.optimalGraphEstimates_of_affine
#check ZilberPink.Coordinates.Variation.finite_of_affine_basis
#check ZilberPink.Coordinates.Variation.FullMonodromyLie.exists_nonarithmetic_frozen_optimum
#check ZilberPink.Coordinates.Variation.FullMonodromyLie.frozen_obstruction
#check ZilberPink.Coordinates.Variation.FullMonodromyLie.frozen_numerical_curve
#check ZilberPink.Coordinates.AffineLine.energy_zero_iff_period
#check ZilberPink.Coordinates.AffineLine.period_energy_gap
#check ZilberPink.Coordinates.Variation.wholeValues_zero_iff_period

#check ZilberPink.Trace.exists_trace_markings
#check ZilberPink.Trace.Markings.depth_powers
#check ZilberPink.Trace.Markings.continuous_extension
#check ZilberPink.Trace.Markings.eventual_congruence_of_rectangles
#check ZilberPink.Trace.Markings.finite_orbit_of_precision
#check ZilberPink.Entropy.swap_entropy
#check ZilberPink.Entropy.identity_shear_entropy
#check ZilberPink.Energy.Hermitian.FlatCover
#check ZilberPink.Energy.Cut.PuncturedLine
#check ZilberPink.Energy.Hermitian.FlatMetric
#check ZilberPink.Energy.Hermitian.LogField
#check ZilberPink.Energy.Hermitian.densities_eq
#check ZilberPink.Energy.Disk.LocallyApproximated
#check ZilberPink.Energy.large_short_trace
#check ZilberPink.Energy.Cut.PuncturedLine.short_traces
#check ZilberPink.Energy.Cut.PuncturedLine.finite_orbit_iff
#check ZilberPink.Energy.Cut.PuncturedLine.zero_iff_finite
#check ZilberPink.Energy.Cut.PuncturedLine.inverse_bound
#check ZilberPink.Energy.Cut.PuncturedLine.compact_le_whole
#check ZilberPink.Energy.Cut.PuncturedLine.whole_zero_iff_finite
#check ZilberPink.Energy.Cut.PuncturedLine.scalar_le
#check ZilberPink.Energy.Cut.PuncturedLine.scalar_traces
#check ZilberPink.Energy.Cut.PuncturedLine.finite_scalar_characters
#check ZilberPink.Energy.Cut.PuncturedLine.scalar_zero_iff_finite
#check ZilberPink.Energy.Cut.PuncturedLine.scalar_inverse_bound
#check ZilberPink.Energy.Cut.PuncturedLine.low_energy_unique
#check ZilberPink.Energy.Cut.PuncturedLine.fiber_estimates
#check ZilberPink.Energy.Cut.scalarEnergy_eq
#check ZilberPink.Energy.Weak.flux_of_variation_limit
#check ZilberPink.Energy.Cutoff.exists_cusp
#check ZilberPink.Energy.PathDisks.chain_of_subarc
#check ZilberPink.Energy.PathDisks.planar_subarc
#check ZilberPink.Energy.eventual_variable_lifting
#check ZilberPink.PairedFlags.meridianSpan_simple
#check ZilberPink.PairedFlags.hasShears_of_simple_kernel
#check ZilberPink.PairedFlags.hasShears_of_liftsFixed
#check ZilberPink.PairedFlags.ShearFamily.hasShears_of_generators
#check ZilberPink.PairedFlags.Diagram.orbitBlock
#check ZilberPink.PairedFlags.Logarithm.exists_loop
#check ZilberPink.PairedFlags.Graph.integral_overlap
#check ZilberPink.Coordinates.Variation.SquareSpan.Coefficients.unique
#check ZilberPink.Coordinates.Variation.SquareSpan.Coefficients.graphTest
#check ZilberPink.Coordinates.Variation.MonodromySplit.eq_one_of_simple_flagGerm
#check ZilberPink.Coordinates.Variation.MonodromySplit.existsUnique_recovery
#check ZilberPink.Coordinates.Variation.MonodromySplit.unique_lie_comparison

#check ZilberPink.Arithmetic.tangent_iff_lie
#check ZilberPink.Coordinates.Variation.monodromy_tangent_dense
#check ZilberPink.Arithmetic.finite_traceOrbit_of_curve
#check ZilberPink.Coordinates.Variation.MonodromySplit.rational_orbit_iff
#check ZilberPink.Coordinates.Variation.MonodromySplit.padic_orbit_iff
#check ZilberPink.Coordinates.Variation.MonodromySplit.nondegenerate_killing
#check ZilberPink.Coordinates.Variation.MonodromySplit.AdjointExtension.finiteIndex_idealAction
#check ZilberPink.Coordinates.Variation.MonodromySplit.exists_betti_square
#check ZilberPink.Coordinates.Variation.MonodromySplit.diagonalMatrix_loop
#check ZilberPink.Coordinates.Variation.MonodromySplit.diagonalMatrix_transported_torus
#check ZilberPink.Coordinates.ModelObj.finiteOptima_of_betti_square
#check ZilberPink.Coordinates.HodgeRotation.existsUnique_flat_rotation
#check ZilberPink.Coordinates.LatticeAtlas.PointData.rotationCharts_of_twistedDifferential
#check ZilberPink.Coordinates.LatticeAtlas.PointData.RotationCharts.variation_data
#check ZilberPink.Separation.Follows.order_affine_lt
#check ZilberPink.Separation.Follows.closure_separatedOn_affine
#check ZilberPink.Separation.FollowsRational.closure_separatedOn
#check ZilberPink.Separation.SeparatedOn.eq_zero_iff

/- Explicit signatures catch accidental strengthening of the premises. -/
open ZilberPink ZilberPink.Coordinates in
example {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r) (hs : M.Smooth)
    {z x : X} {v : Vec r} (hv : V.FiniteMonodromyOrbit z v) (γ : Path (M.point z) (M.point x)) (p : ℤ) :
    (V.transportChange γ).l.mulVec (hodgeComponent V.label (V.H z z) v p) =
      hodgeComponent V.label (V.H x x) ((V.transportChange γ).l.mulVec v) p :=
  V.transport_hodgeComponent_smooth hs hv γ p

open ZilberPink ZilberPink.Coordinates in
example {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r) (hs : M.Smooth) (z : X) :
    V.genericGroup z ⊆ groupNormalizer (V.algebraicMonodromy z) ∧
      lieSpace (V.rational_algebraicMonodromy z) ≤ derivedSpan (V.genericGroup z) ∧
      ∀ D : V.DerivedSplit hs z, D.E.space = V.monodromySpace z ∧
        D.F.space = EndHodge.subspace (derivedSpan (V.genericGroup z) ⊓ V.monodromyCentralizer z) ∧
        D.moving.variation.FullMonodromyLie hs z :=
  ⟨V.normalMonodromy_smooth hs z, (V.monodromy_ideal hs z).1, fun D => D.identified⟩

open ZilberPink ZilberPink.Coordinates in
example {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r) (hs : M.Smooth) (z : X) (hd : V.monodromyDimension z ≤ 3) :
    let Γ := V.monodromyGroup z ⊔ V.integralDomainGroup hs z
    let hΓ : V.monodromyGroup z ≤ Γ := le_sup_left
    V.ArithmeticLevel hs z Γ ∧ V.chosenImageNumerical hΓ = ∅ ∧
      V.chosenCombined hΓ (V.hodgeSingular hΓ) = ∅ ∧ V.ChosenConclusion hΓ (V.hodgeSingular hΓ) :=
  V.domainConclusion_sup_small_monodromy hs z hd

open ZilberPink.Coordinates in
example (P : (B : ModelObj) → WeightedVariation B.M 0 → Prop) :
    RealizesMoving P → ArithmeticPowers P → NoncompactGeometry → ArithmeticFiniteness :=
  arithmeticFiniteness_of_loopRealizations P

open ZilberPink.Coordinates in
example : FullLieArithmetic → NoncompactGeometry → ArithmeticFiniteness :=
  arithmeticFiniteness_of_fullMonodromy

#print ZilberPink.Coordinates.Variation.MovingLoopRealization
#print ZilberPink.Coordinates.Variation.LoopMap
#print ZilberPink.Coordinates.RealizesMoving
#print ZilberPink.Coordinates.ArithmeticPowers
#check ZilberPink.Coordinates.Variation.finiteOptima_of_moving_inclusion
#check ZilberPink.Coordinates.Variation.domainConclusion_small_monodromy
#check ZilberPink.Coordinates.Variation.exists_hodgeIdentification_of_loop_trace
#check ZilberPink.Coordinates.Variation.isSemisimple_monodromyLie
#check ZilberPink.Coordinates.Variation.monodromy_trace_field
#check ZilberPink.Coordinates.Variation.MonodromySplit.numerical_empty_of_full_moving
#check ZilberPink.Coordinates.noncompactFixedPart
#check ZilberPink.Coordinates.ProjectiveModel.exists_maximum_of_plot_max
#check ZilberPink.Coordinates.FixedPart.exists_goodPencil

open ZilberPink ZilberPink.Coordinates in
example {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r) (hs : M.Smooth) (hk : M.ClassicallyCompact) (z : X) :
    V.genericGroup z ⊆ groupNormalizer (V.algebraicMonodromy z) ∧
      ∃ D : V.MonodromySplit hs z, D.moving.variation.FullMonodromyLie hs z ∧
        D.s = V.monodromyDimension z ∧ D.joint.V.data.e = V.data.e ∧ D.joint.V.data.special = V.data.special := by
  obtain ⟨D⟩ := V.exists_monodromySplit_compact hs z hk
  exact ⟨V.normalMonodromy_compact hs z hk, D, D.fullLie, D.rank_eq, D.defect, D.special⟩

open ZilberPink ZilberPink.Coordinates in
example {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r) (hs : M.Smooth) (he : V.HasCompactExtension)
    {z : X} {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ)
    (hl : V.DomainLevel hs z Γ) (hd : V.monodromyDimension z ≤ 3) :
    V.FiniteOptima ∧ V.chosenImageNumerical hΓ = ∅ ∧ V.ChosenConclusion hΓ (V.hodgeSingular hΓ) :=
  V.domainConclusion_extension_of_small_monodromy hs he hΓ hl hd

open ZilberPink.Coordinates in
example : FullLieArithmetic → NoncompactFixedPart → NoncompactGeometry → ArithmeticFiniteness :=
  arithmeticFiniteness_of_fullLie

open ZilberPink.Coordinates in
example : RepresentedInputs → NoncompactGeometry → ArithmeticFiniteness :=
  arithmeticFiniteness_of_represented

#print ZilberPink.Coordinates.Variation.HasCompactExtension
#print ZilberPink.Coordinates.ProjectiveModel.FixedPart
#print ZilberPink.Coordinates.ProjectiveModel.FullLieRealizations
#print ZilberPink.Coordinates.WeightedVariation.RepresentedOnCover
#check ZilberPink.Coordinates.Variation.lie_algebraicMonodromy_le_derivedSpan
#check ZilberPink.Coordinates.Variation.domainConclusion_full_of_extension
#check ZilberPink.Coordinates.ModelObj.ArithmeticListFinite.tensor
#check ZilberPink.Coordinates.Variation.transport_hodgeComponent
#check ZilberPink.Coordinates.Variation.domainConclusion_compact_of_small_monodromy

open ZilberPink ZilberPink.Coordinates in
example {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r) (hs : M.Smooth) (z : X) :
    ∃ D : V.DerivedSplit hs z, D.fixed.variation.data.p (whole X) = 0 ∧
      D.moving.variation.NoFixedSubsystem ∧ D.joint.V.data.e = V.data.e ∧
      D.joint.V.data.special = V.data.special ∧ (D.ArithmeticMoving → V.FiniteOptima) := by
  obtain ⟨D⟩ := V.exists_derivedSplit hs z
  exact ⟨D, D.zero, D.reduced, D.defect, D.special, D.finiteOptima⟩

open ZilberPink ZilberPink.Coordinates in
example {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r) (hs : M.Smooth) (z : X)
    (D : V.DerivedSplit hs z) (h : D.moving.variation.data.a (whole X) ≤ 1)
    (Γ : Subgroup (RationalChange r)) (hΓ : V.monodromyGroup z ≤ Γ)
    (hl : V.ArithmeticLevel hs z Γ) (hk : M.ClassicallyCompact) :
    V.chosenImageNumerical hΓ = ∅ ∧ V.ChosenConclusion hΓ (V.hodgeSingular hΓ) :=
  ⟨(D.small hΓ h).2.1, (D.small hΓ h).2.2 hl.domain hk⟩

open ZilberPink ZilberPink.Coordinates in
example {X T : Type} [TopologicalSpace X] [IrreducibleSpace X]
    [TopologicalSpace T] [IrreducibleSpace T] {n m : ℕ}
    {M : ProjectiveModel X n} {N : ProjectiveModel T m} {f : X → T}
    (hf : M.RegularInCharts N f) (hs : M.Smooth) (ht : N.Smooth)
    (L : List (PureSlot M)) (K : List (PureSlot N))
    (h : (K.map (PureSlot.pullback hf)).Sublist L) (Z Y : Subvariety X) (hle : Z ≤ Y) :
    0 ≤ PureSlot.a L Z - PureSlot.a K (hf.imageClosure Z) ∧
      PureSlot.a L Z - PureSlot.a K (hf.imageClosure Z) ≤ PureSlot.a L Y - PureSlot.a K (hf.imageClosure Y) :=
  PureSlot.increment hf hs ht h hle

open ZilberPink.Coordinates in
example : MovingInputs → NoncompactGeometry → ArithmeticFiniteness := arithmeticFiniteness_of_moving

#print ZilberPink.Coordinates.RegularHom
#print ZilberPink.Coordinates.torusHull
#check ZilberPink.Coordinates.RegularHom.map_lieSpace_torusHull
#check ZilberPink.Coordinates.JointFrame.endOrbitRank
#print ZilberPink.Coordinates.PureSlot.frame
#check ZilberPink.Coordinates.PureSlot.a_eq_endSum
#check ZilberPink.Coordinates.Variation.endomorphisms_period
#check ZilberPink.Coordinates.Variation.endomorphisms_numerical
#check ZilberPink.Coordinates.Variation.endomorphisms_finiteOptima
#check ZilberPink.Coordinates.Variation.period_zero_iff_finite_monodromy
#check ZilberPink.Coordinates.Variation.domainConclusion_compact_low_rank_summand
#check ZilberPink.Coordinates.Variation.LocalFixedProjection.shift
#check ZilberPink.Coordinates.Variation.LocalHodgeQuotient.fixed_of_kernel_lower_bound
#check ZilberPink.Coordinates.WeightedVariation.exists_frozen_axis
#check ZilberPink.Coordinates.WeightedVariation.exists_frozen_shift
#check ZilberPink.Coordinates.WeightedVariation.finiteOptima_plus_of_period_zero
#check ZilberPink.Coordinates.ModelObj.arithmeticJointFinite_iff_ofFn
#check ZilberPink.Coordinates.ModelObj.finiteOptima_plus_of_arithmetic_power
#print ZilberPink.Coordinates.IntegralEmbedding
#print ZilberPink.Coordinates.Variation.Subsystem
#print ZilberPink.Coordinates.derivedSpan
#print ZilberPink.Coordinates.Variation.CapturesBrackets
#check ZilberPink.Coordinates.EndHodge.orbit_rank_of_injection
#check ZilberPink.Coordinates.Variation.exists_derivedVariation
#check ZilberPink.Coordinates.Variation.endSubsystem_original
#print ZilberPink.Coordinates.Variation.NoFixedSubsystem
#print ZilberPink.Coordinates.Variation.fixedSpaces
#check ZilberPink.Coordinates.Variation.largestFixed_isGreatest
#print ZilberPink.Coordinates.Variation.DerivedSplit
#check ZilberPink.Coordinates.Variation.exists_derivedSplit
#check ZilberPink.Coordinates.Variation.DerivedSplit.fixed_eq_largest
#check ZilberPink.Coordinates.Variation.DerivedSplit.reduced_compact
#check ZilberPink.Coordinates.Variation.DerivedSplit.small
#check ZilberPink.Coordinates.Variation.FiniteOptima.of_finite_fibers
#print ZilberPink.Coordinates.ModelObj.ArithmeticJointFinite
#print ZilberPink.Coordinates.WeightedVariation.MovingRealization
#print ZilberPink.Coordinates.Variation.AdjointCover
#check ZilberPink.Coordinates.Variation.AdjointCover.finite_of_realization
#print ZilberPink.Coordinates.Variation.DerivedSplit.ArithmeticMoving
#print ZilberPink.Coordinates.MovingInputs
#print ZilberPink.Coordinates.NoncompactGeometry
#print axioms ZilberPink.Coordinates.Variation.exists_derivedSplit
#print axioms ZilberPink.Coordinates.arithmeticFiniteness_of_moving

open ZilberPink ZilberPink.Coordinates in
example {X T : Type} [TopologicalSpace X] [IrreducibleSpace X]
    [TopologicalSpace T] [IrreducibleSpace T] {n m : ℕ} {w : ℤ}
    {M : ProjectiveModel X n} {N : ProjectiveModel T m} {f : X → T}
    (hf : M.RegularInCharts N f) (hs : M.Smooth) (ht : N.Smooth)
    (L : List (WeightedVariation M w)) (K : List (WeightedVariation N w))
    (h : (K.map (WeightedVariation.pullback hf)).Sublist L) (Z Y : Subvariety X) (hle : Z ≤ Y) :
    let V := (WeightedVariation.sum L).V
    let W := (WeightedVariation.sum K).V
    0 ≤ V.data.a Z - W.data.a (hf.imageClosure Z) ∧
      V.data.a Z - W.data.a (hf.imageClosure Z) ≤ V.data.a Y - W.data.a (hf.imageClosure Y) :=
  ⟨sub_nonneg.mpr ((WeightedVariation.quotient_of_pullback_sublist hf h).orbit_le_imageClosure ht Z),
    WeightedVariation.increment_of_pullback_sublist hf hs ht h hle⟩

open ZilberPink ZilberPink.Coordinates in
example {X T : Type} [TopologicalSpace X] [TopologicalSpace T] {n m : ℕ}
    {M : ProjectiveModel X n} {N : ProjectiveModel T m} {f : X → T}
    (hf : M.RegularInCharts N f) (Y : Subvariety X) :
    ∃ B : ℕ, ∀ t : T,
      let S := maximalMembers (inside ((Y : Set X) ∩ f ⁻¹' {t}))
      S.Finite ∧ S.ncard ≤ B ∧ ∀ Z ∈ S, sdim Y - sdim (hf.imageClosure Y) ≤ sdim Z := by
  obtain ⟨B, hB⟩ := hf.bound_components_fiberIn Y
  exact ⟨B, fun t => ⟨(hB t).1, (hB t).2, fun _ hZ => hf.fiber_dim hZ⟩⟩

#print ZilberPink.Coordinates.MTQuotient
#print ZilberPink.Coordinates.MTQuotient.Compatible
#check ZilberPink.Coordinates.MTQuotient.Compatible.image_pointGroup
#check ZilberPink.Coordinates.MTQuotient.Compatible.image_lie
#check ZilberPink.Coordinates.MTQuotient.Compatible.strict_lie
#print ZilberPink.Coordinates.Variation.LocalHodgeQuotient
#check ZilberPink.Coordinates.Variation.LocalHodgeQuotient.projectionRanks
#check ZilberPink.Coordinates.Variation.pullback_ranks
#check ZilberPink.Coordinates.Variation.pullback_period
#check ZilberPink.Coordinates.WeightedVariation.projectionRanks_of_pullback_sublist
#check ZilberPink.Coordinates.WeightedVariation.max_of_pullback_sublist
#check ZilberPink.PrimeChart.uniform_components
#check ZilberPink.Coordinates.ProjectiveModel.RegularInCharts.bound_components_fiberIn
#check ZilberPink.Coordinates.ProjectiveModel.RegularInCharts.fiber_dim
#check ZilberPink.Coordinates.ProjectiveModel.RegularInCharts.sdim_imageClosure_eq_of_injOn


open ZilberPink ZilberPink.Coordinates in
example (D B : ModelObj) (A : D.X → Set B.X) {w : ℤ} (W : WeightedVariation B.M w)
    (hc : D.ClosedFamily B A)
    (h : let m := (Order.height (whole D.X)).toNat + 1
      (optima (D.joint B W m).V.data.e (inside ((D.packed B).input A m))).Finite) :
    ∃ N : ℕ, ∀ b, (optima W.V.data.e (inside (A b))).Finite ∧
      (optima W.V.data.e (inside (A b))).ncard ≤ N :=
  D.uniform_optima_of_power B A W hc h

open ZilberPink.Coordinates in
example : PowerInputs → ArithmeticFiniteness := arithmeticFiniteness_of_powerInputs

#print ZilberPink.Coordinates.Variation.LocalHodgeSubobject
#check ZilberPink.Coordinates.Variation.LocalHodgeQuotient.of_subquotient
#print ZilberPink.Coordinates.ModelObj.ArithmeticPowerFinite
#print ZilberPink.Coordinates.ClosedUnderPowers
#print ZilberPink.Coordinates.Variation.PowerRealization
#print ZilberPink.Coordinates.Variation.DomainGeometry
#print ZilberPink.Coordinates.PowerInputs
#check ZilberPink.Coordinates.ModelObj.power_laws
#check ZilberPink.Coordinates.ModelObj.exists_coefficient_family
#check ZilberPink.Coordinates.ModelObj.finiteOptima_of_arithmetic_powers
#check ZilberPink.Coordinates.ModelObj.comparisonFamily_of_power_estimates
#check ZilberPink.Coordinates.ModelObj.finiteOptima_pullback
#check ZilberPink.Coordinates.finiteOptima_iff_arithmetic
#check ZilberPink.Coordinates.Variation.PowerRealization.ofMap
#check ZilberPink.Coordinates.Variation.PowerRealization.finiteOptima
#check ZilberPink.Coordinates.Variation.domainConclusion_of_powerRealization
#print axioms ZilberPink.Coordinates.arithmeticFiniteness_of_powerInputs

open ZilberPink ZilberPink.Coordinates in
example {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r) (hs : M.Smooth) (hk : M.ClassicallyCompact)
    (z : X) (Γ : Subgroup (RationalChange r)) (hΓ : V.monodromyGroup z ≤ Γ)
    (hl : V.ArithmeticLevel hs z Γ) :
    IsClosed (V.chosenPeriodMap hΓ ⁻¹' V.hodgeSingular hΓ) :=
  V.isClosed_domainSingular_preimage_compact hs hΓ hl.domain hk

open ZilberPink ZilberPink.Coordinates in
example {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r) (hs : M.Smooth) (hk : M.ClassicallyCompact)
    (z : X) (Γ : Subgroup (RationalChange r)) (hΓ : V.monodromyGroup z ≤ Γ)
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u)
    (hI : ∀ e ∈ Γ, e.integral)
    (hf : ∀ W ∈ V.comparisonLoci (V.chosenPeriodMap hΓ ⁻¹' V.periodSingular hΓ),
      Nonempty (ComparisonFamily V (W : Set X))) :
    V.ChosenConclusion hΓ (V.periodSingular hΓ) :=
  V.periodConclusion_of_inputs hΓ hQ hI hs
    ⟨fun h => (h hk).elim, fun h => (h hk).elim, fun h => (h hk).elim, hf⟩

#print ZilberPink.Coordinates.CompactImagePresentation
#check ZilberPink.Coordinates.CompactImagePresentation.exists_good_projection
#check ZilberPink.Coordinates.CompactImagePresentation.Good.exists_extended_sheets
#check ZilberPink.Coordinates.CompactImagePresentation.zerosAt
#check ZilberPink.Coordinates.CompactImagePresentation.singular_any_zerosAt
#check ZilberPink.Coordinates.DomainQuotient.EmbeddingChart.regular_iff
#check ZilberPink.Coordinates.Variation.compact_embedded_periodImage
#check ZilberPink.Coordinates.Variation.analytic_domainPeriodImage_compact
#check ZilberPink.Coordinates.Variation.analytic_domainSingular_compact
#check ZilberPink.Coordinates.Variation.isClosed_domainSingular_preimage_compact
#check ZilberPink.Coordinates.Variation.isClosed_periodSingular_preimage_compact

open ZilberPink ZilberPink.Coordinates in
example {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r) (hs : M.Smooth) (hk : M.ClassicallyCompact)
    (z : X) (Γ : Subgroup (RationalChange r)) (hΓ : V.monodromyGroup z ≤ Γ)
    (hl : V.ArithmeticLevel hs z Γ) (hp : V.data.p (whole X) = V.data.a (whole X)) :
    V.chosenImageNumerical hΓ = ∅ ∧
      locus (V.chosenCombined hΓ (V.hodgeSingular hΓ)) = V.chosenPeriodMap hΓ ⁻¹' V.hodgeSingular hΓ ∧
      V.ChosenConclusion hΓ (V.hodgeSingular hΓ) :=
  V.domainConclusion_compact_full hs hΓ hl.domain hk hp

#check ZilberPink.ComplexGerms.analyticAt_orbitSum
#check ZilberPink.Coordinates.AnalyticParametrizations.eq_of_interior
#check ZilberPink.Coordinates.ProjectiveModel.finiteLocus_of_count_strata
#check ZilberPink.Coordinates.PolarizedQuotient.eventually_analytic_pullback
#check ZilberPink.Coordinates.DomainQuotient.AnalyticSubset.of_proper_projections
#check ZilberPink.Coordinates.Variation.interior_domainPeriodImage_iff
#check ZilberPink.Coordinates.Variation.full_domainPeriodImage_iff
#check ZilberPink.Coordinates.Variation.surjective_hodgePeriodMap_compact
#check ZilberPink.Coordinates.Variation.eventually_regular_domain
#check ZilberPink.Coordinates.Variation.isClosed_domainSingular_preimage_classical
#check ZilberPink.Coordinates.Variation.near_hodgeSingular_of_count
#check ZilberPink.Coordinates.Variation.isClosed_periodStabilizerCount
#check ZilberPink.Coordinates.Variation.special_periodStabilizerCount
#check ZilberPink.Coordinates.Variation.analytic_domainPeriodImage_closure_iff
#check ZilberPink.Coordinates.Variation.domainConclusion_full_of_dense
#check ZilberPink.Coordinates.Variation.domainConclusion_compact_full
#check ZilberPink.Coordinates.Variation.domainConclusion_compact_full_torsionFree

#check ZilberPink.Coordinates.Variation.domainConclusion_full_of_components

open ZilberPink ZilberPink.Coordinates in
example {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r) (hs : M.Smooth)
    (z : X) (Γ : Subgroup (RationalChange r)) (hΓ : V.monodromyGroup z ≤ Γ)
    (hl : V.ArithmeticLevel hs z Γ)
    (h : r ≤ 3 ∨ V.data.p (whole X) = 0 ∨ V.data.a (whole X) ≤ 1) :
    V.chosenImageNumerical hΓ = ∅ ∧ V.chosenCombined hΓ (V.hodgeSingular hΓ) = ∅ ∧
      V.ChosenConclusion hΓ (V.hodgeSingular hΓ) :=
  V.domainConclusion_of_small hs hΓ hl.domain h

open ZilberPink ZilberPink.Coordinates in
example {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r) (hs : M.Smooth) (hk : M.ClassicallyCompact)
    (z : X) (Γ : Subgroup (RationalChange r)) (hΓ : V.monodromyGroup z ≤ Γ)
    (hl : V.ArithmeticLevel hs z Γ) :
    V.ChosenConclusion hΓ (V.hodgeSingular hΓ) ↔
      V.BoundedBasisHeights z (V.chosenMaxima hΓ (V.hodgeSingular hΓ)) :=
  V.domainConclusion_iff_boundedBasisHeights hs hΓ hl.domain hk

open ZilberPink.Coordinates in
example : ArithmeticFiniteness ↔ IntegralArithmeticFiniteness := arithmeticFiniteness_iff_integral

open ZilberPink.Coordinates in
example : ArithmeticInputs → ArithmeticFiniteness := arithmeticFiniteness_of_inputs

#print ZilberPink.Coordinates.ArithmeticFiniteness
#print ZilberPink.Coordinates.IntegralArithmeticFiniteness
#print ZilberPink.Coordinates.ArithmeticInputs
#print ZilberPink.Coordinates.Variation.ArithmeticLevel
#print ZilberPink.Coordinates.Variation.integralDomainGroup
#print ZilberPink.Coordinates.Variation.hodgeDomain
#print ZilberPink.Coordinates.Variation.hodgeSingular
#print ZilberPink.Coordinates.Variation.domainSingular
#print ZilberPink.Coordinates.DomainQuotient.Regular
#check ZilberPink.Coordinates.arithmeticFiniteness_iff_integral
#check ZilberPink.Coordinates.arithmeticFiniteness_of_inputs
#check ZilberPink.Coordinates.domainFiniteness_iff_hodgeFiniteness
#check ZilberPink.Coordinates.Variation.exists_arithmeticLevel
#check ZilberPink.Coordinates.Variation.integralGenericGroup_relIndex_monodromy
#check ZilberPink.Coordinates.Variation.ArithmeticLevel.extension
#check ZilberPink.Coordinates.Variation.arithmeticLevel_of_commensurable
#check ZilberPink.Coordinates.Variation.exists_integralPresentation
#check ZilberPink.Coordinates.Variation.ReferenceLattice.arithmeticLevel_iff
#check ZilberPink.Coordinates.Variation.IntegralPresentation.preimage_eq
#check ZilberPink.Coordinates.Variation.hodgeClasses_eq
#check ZilberPink.Coordinates.Variation.connectedComponentIn_hodgeDomain
#check ZilberPink.Coordinates.Variation.exists_hodgeParameter
#check ZilberPink.Coordinates.Variation.domainParameter_covers
#check ZilberPink.Coordinates.Variation.holomorphic_iff_domainParameter
#check ZilberPink.Coordinates.Variation.hodgeSingular_eq
#check ZilberPink.Coordinates.Variation.compact_regular_hodgePeriodImage_dimension
#check ZilberPink.Coordinates.Variation.domainConclusion_of_small
#check ZilberPink.Coordinates.Variation.domainConclusion_iff_boundedBasisHeights
#check ZilberPink.Coordinates.Variation.domainConclusion_iff_boundedPairings
#check ZilberPink.Coordinates.Variation.domainConclusion_iff_exceptional_periods_compact

open ZilberPink ZilberPink.Coordinates in
example {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r) (hs : M.Smooth) (hk : M.ClassicallyCompact)
    (z : X) (Γ : Subgroup (RationalChange r)) (hΓ : V.monodromyGroup z ≤ Γ)
    (hl : V.ArithmeticLevel hs z Γ) (Y : Subvariety X) (k : ℕ) :
    (∃ p ∈ V.domainPeriodImage hΓ (V.hodgeDomain z) Y,
      DomainQuotient.Regular (closure (V.domainPeriodImage hΓ (V.hodgeDomain z) Y)) p k) ↔
      k = (V.data.p Y).toNat :=
  V.exists_regular_domainPeriodImage_iff hs hΓ hl.domain hk Y k

#check ZilberPink.Coordinates.Variation.dense_regular_domainPeriodImage
#check ZilberPink.Coordinates.Variation.regular_domainPeriodImage_dimension

open ZilberPink ZilberPink.Coordinates in
example {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r) (hs : M.Smooth)
    (hr : r ≤ 3) (z : X) (Γ : Subgroup (RationalChange r)) (hΓ : V.monodromyGroup z ≤ Γ)
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u)
    (hI : ∀ e ∈ Γ, e.integral) :
    V.chosenImageNumerical hΓ = ∅ ∧ V.chosenCombined hΓ (V.periodSingular hΓ) = ∅ ∧
      V.ChosenConclusion hΓ (V.periodSingular hΓ) :=
  V.periodConclusion_low_rank hΓ hQ hI hs hr

open ZilberPink ZilberPink.Coordinates in
example {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r) (hs : M.Smooth)
    (hk : M.ClassicallyCompact) (hp : V.data.p (whole X) = 1)
    (z : X) (Γ : Subgroup (RationalChange r)) (hΓ : V.monodromyGroup z ≤ Γ)
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u)
    (hI : ∀ e ∈ Γ, e.integral) :
    V.ChosenConclusion hΓ (V.periodSingular hΓ) ↔
      (V.chosenPeriodMap hΓ '' {x | V.pointOrbitRank x + 2 ≤ V.data.a (whole X)}).Finite :=
  V.periodConclusion_iff_exceptional_periods_compact hΓ hQ hI hs hk hp

open ZilberPink ZilberPink.Coordinates in
example {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r) (hs : M.Smooth) (hk : M.ClassicallyCompact)
    (z : X) (Γ : Subgroup (RationalChange r)) (hΓ : V.monodromyGroup z ≤ Γ)
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u)
    (hI : ∀ e ∈ Γ, e.integral) :
    V.ChosenConclusion hΓ (V.periodSingular hΓ) ↔
      V.BoundedBasisHeights z (V.chosenMaxima hΓ (V.periodSingular hΓ)) :=
  V.periodConclusion_iff_boundedBasisHeights_compact hΓ hQ hI hs hk

open ZilberPink.Coordinates in
example (r b : ℕ) :
    ∃ m k : ℕ, ∀ (w : ℤ) (a : Fin r → ℤ), MatrixWords.characterDegree w a ≤ b →
      ∀ B : Mat r, B.det ≠ 0 → ∃ D : Tensor.LineDetector (pointGroup w a B), D.m = m ∧ D.k ≤ k :=
  Tensor.uniform_pointGroup_detector r b

#print ZilberPink.Coordinates.Variation.OptimalGraphEstimates
#check ZilberPink.Coordinates.Variation.optimalGraphEstimates_iff
#check ZilberPink.Coordinates.Variation.MarkedGraph.OrdinaryInput.full_inclusion
#print ZilberPink.Coordinates.Variation.basesBelow
#print ZilberPink.Coordinates.Variation.chosenMaxima
#check ZilberPink.Coordinates.Variation.periodConclusion_iff_boundedPairings_compact
#check ZilberPink.Coordinates.MatrixWords.exists_word_pointGroup
#check ZilberPink.Elimination.uniform_projection
#check ZilberPink.Coordinates.pointGroup_boundedEquations
#check ZilberPink.Coordinates.MatrixWords.lie_groupClosure_le
#print ZilberPink.Coordinates.Tensor.pointBasisHeight
#print ZilberPink.Coordinates.Tensor.BasisBound
#check ZilberPink.Coordinates.Tensor.subpower_pointBasisHeight_iff_lie_span
#print ZilberPink.Coordinates.Variation.SampleFlag
#check ZilberPink.Coordinates.Variation.precision_tests_of_sampleFlags

#print ZilberPink.Coordinates.PeriodFiniteness
#print ZilberPink.Coordinates.Variation.PeriodInputs
#print ZilberPink.Coordinates.Variation.periodSingular
#print ZilberPink.Coordinates.Variation.PeriodModel
#print ZilberPink.Coordinates.PolarizedQuotient.FrameHolomorphic
#print ZilberPink.Coordinates.PolarizedQuotient.RegularQuotient
#print ZilberPink.Coordinates.PolarizedQuotient.ModelGerm
#check ZilberPink.Coordinates.periodFiniteness_of_inputs
#check ZilberPink.Coordinates.Variation.PeriodModel.conclusion
#check ZilberPink.Coordinates.Variation.PeriodModel.preimage
#check ZilberPink.Coordinates.PolarizedQuotient.frameHolomorphic_iff_extension
#check ZilberPink.Coordinates.PolarizedQuotient.regularQuotient_iff
#check ZilberPink.Coordinates.PolarizedQuotient.regularQuotient_of_slice_le_one
#check ZilberPink.Coordinates.Variation.periodSingular_eq_of_torsionFree
#check ZilberPink.Coordinates.Variation.periodConclusion_low_rank
#check ZilberPink.Coordinates.Variation.periodConclusion_period_zero
#check ZilberPink.Coordinates.Variation.periodConclusion_domain_le_one
#check ZilberPink.Coordinates.Variation.periodConclusion_monodromy_domain_le_one
#check ZilberPink.Coordinates.Variation.periodSingular_preimage_ne_univ_compact
#check ZilberPink.Coordinates.Variation.finite_periodSingular_compact_curve
#check ZilberPink.Coordinates.Variation.isClosed_periodSingular_preimage_compact_curve
#check ZilberPink.Coordinates.Variation.periodConclusion_iff_numerical_compact_curve
#check ZilberPink.Coordinates.Variation.periodConclusion_iff_exceptional_periods_compact
#check ZilberPink.Coordinates.Variation.periodConclusion_compact_curve_of_family
#check ZilberPink.Coordinates.Variation.period_pos_of_comparisonLoci
#print axioms ZilberPink.Coordinates.Variation.periodConclusion_low_rank
#print axioms ZilberPink.Coordinates.Variation.periodConclusion_domain_le_one
#print axioms ZilberPink.Coordinates.Variation.periodConclusion_iff_exceptional_periods_compact
#print axioms ZilberPink.Coordinates.periodFiniteness_of_inputs

open ZilberPink ZilberPink.Coordinates in
example {n : ℕ} {S : Set (Vec n)} (h : AnalyticCone S) :
    ∃ F : Finset (MvPolynomial (Fin n) ℂ),
      (∀ p ∈ F, p ≠ 0 ∧ ∃ d : ℕ, 0 < d ∧ p.IsHomogeneous d) ∧
      S = {x | ∀ p ∈ F, MvPolynomial.eval x p = 0} :=
  h.exists_homogeneous_equations

open ZilberPink ZilberPink.Coordinates in
example {X : Type} [TopologicalSpace X] {n r d : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r) (hw : V.weight = 0)
    (hs : M.SmoothOfDim d) (hp : M.Projective) : V.HasBoundedComponents :=
  V.boundedComponents_of_projective hw hs hp

open ZilberPink ZilberPink.Coordinates in
example {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r) (hs : M.Smooth)
    (hr : r ≤ 3) (z : X) (Γ : Subgroup (RationalChange r)) (hΓ : V.monodromyGroup z ≤ Γ)
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u)
    (hI : ∀ e ∈ Γ, e.integral) (hfree : ∀ e ∈ Γ, IsOfFinOrder e → e = 1) :
    V.chosenImageNumerical hΓ = ∅ ∧ V.chosenCombined hΓ (V.closureSingular hΓ) = ∅ ∧
      V.ChosenConclusion hΓ (V.closureSingular hΓ) :=
  V.closureConclusion_low_rank hΓ hQ hI hfree hs hr

#print ZilberPink.Coordinates.TorsionFreeFiniteness
#print ZilberPink.Coordinates.Variation.ClosureInputs
#print ZilberPink.Coordinates.Variation.closureSingular
#print ZilberPink.Coordinates.Variation.ImageFactorization.ComparesClosure
#print ZilberPink.Coordinates.Variation.ExtendsFlagsAt
#print ZilberPink.Coordinates.AnalyticCone
#check ZilberPink.Coordinates.Weierstrass.preparation
#check ZilberPink.Coordinates.AnalyticCone.exists_homogeneous_equations
#check ZilberPink.Coordinates.ProjectiveModel.ChartAnalyticSet.exists_homogeneous_equations
#check ZilberPink.Coordinates.ProjectiveModel.classicallyCompact_iff_projective
#check ZilberPink.Coordinates.ProjectiveModel.ChartAnalyticSet.isClosed_iff_boundary
#check ZilberPink.Coordinates.ProjectiveModel.isClosed_coordinateSingular
#check ZilberPink.Coordinates.PolarizedQuotient.exists_openEmbedding_slice
#check ZilberPink.Coordinates.PolarizedQuotient.biholomorphicAt_slicePreimage
#check ZilberPink.Coordinates.torsionFreeFiniteness_of_inputs
#check ZilberPink.Coordinates.Variation.closedTransported_of_projective
#check ZilberPink.Coordinates.Variation.boundedComponents_of_projective
#check ZilberPink.Coordinates.Variation.closedTransported_iff_boundary
#check ZilberPink.Coordinates.Variation.closedTransported_of_boundaryFlags
#check ZilberPink.Coordinates.Variation.boundedComponents_of_closed_counts
#check ZilberPink.Coordinates.Variation.boundedComponents_of_boundaryFlags
#check ZilberPink.Coordinates.Variation.geometry_of_projective
#check ZilberPink.Coordinates.Variation.countable_optima_of_projective
#check ZilberPink.Coordinates.Variation.conclusion_iff_of_projective
#check ZilberPink.Coordinates.Variation.imageConclusion_projective_of_families
#check ZilberPink.Coordinates.Variation.imageConclusion_projective_low_rank
#check ZilberPink.Coordinates.Variation.imageConclusion_projective_of_spread
#check ZilberPink.Coordinates.Variation.period_lt_of_chosen_preimage
#check ZilberPink.Coordinates.Variation.dimPointLie_eq_of_period_zero_smooth
#check ZilberPink.Coordinates.Variation.chosenConclusion_low_rank
#check ZilberPink.Coordinates.Variation.chosenConclusion_iff_numerical_of_period_le_one
#check ZilberPink.Coordinates.Variation.regularAt_slice_low_rank
#check ZilberPink.Coordinates.Variation.closureConclusion_low_rank
#check ZilberPink.Coordinates.Variation.closureConclusion_period_zero
#check ZilberPink.Coordinates.Variation.closureConclusion_domain_le_one
#check ZilberPink.Coordinates.Variation.closureConclusion_monodromy_domain_le_one
#check ZilberPink.Coordinates.Variation.ImageFactorization.closureSingular_preimage
#check ZilberPink.Coordinates.Variation.ImageFactorization.closureConclusion_of_families
#check ZilberPink.Coordinates.Variation.ImageFactorization.closureConclusion_projective_of_families
#print axioms ZilberPink.Coordinates.AnalyticCone.exists_homogeneous_equations
#print axioms ZilberPink.Coordinates.Variation.boundedComponents_of_projective
#print axioms ZilberPink.Coordinates.Variation.closureConclusion_low_rank
#print axioms ZilberPink.Coordinates.Variation.closureConclusion_domain_le_one
#print axioms ZilberPink.Coordinates.torsionFreeFiniteness_of_inputs

open ZilberPink ZilberPink.Coordinates in
example {X : Type} [TopologicalSpace X] {n : ℕ} (M : ProjectiveModel X n)
    (Y : Subvariety X) (D : Set X) (hD : IsClosed D) (hn : ¬ (Y : Set X) ⊆ D) :
    IsPathConnected (M.value ⁻¹' ((Y : Set X) \ D)) :=
  M.isPathConnected_diff hD hn

open ZilberPink ZilberPink.Coordinates in
example {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r) (hs : M.Smooth) (z : X) (A : Set X) :
    V.ImageLocusConclusion z A ↔ LocusConclusion V.data A :=
  V.imageLocusConclusion_iff_smooth hs z A

open ZilberPink ZilberPink.Coordinates in
example {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r) (hs : M.Smooth)
    (hd : sdim (whole X) ≤ 1) (hr : r ≤ 3) (z : X) {A : Set X} (hA : IsClosed A) :
    V.ImageLocusConclusion z A :=
  V.imageConclusion_curve_low_rank_smooth hs hd hr z hA

open ZilberPink ZilberPink.Coordinates in
example {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r) (hs : M.Smooth) (hr : r ≤ 3) (z : X) :
    V.imageNumerical z = ∅ :=
  V.imageNumerical_empty_low_rank hs hr z

#check ZilberPink.Coordinates.Variation.imageConclusion_of_period_zero
#check ZilberPink.Coordinates.Variation.exists_max_group_near_smooth
#print ZilberPink.Coordinates.ImageStrongFiniteness
#check ZilberPink.Coordinates.strongFiniteness_iff_image
#check ZilberPink.Coordinates.strongFiniteness_iff_maximalDetectorBound_of_weight_zero
#check ZilberPink.Coordinates.ProjectiveModel.closure_diff
#check ZilberPink.Coordinates.ProjectiveModel.exists_arc_diff
#check ZilberPink.Coordinates.Variation.groupPath_to_maximal_smooth
#check ZilberPink.Coordinates.Variation.periodBoundGerm_iff_smooth
#check ZilberPink.Coordinates.Variation.exists_joint_ranks
#check ZilberPink.Coordinates.Variation.domain_eq_iff_group_eq_smooth
#check ZilberPink.Coordinates.Variation.imageConclusion_curve_iff_smooth
#check ZilberPink.Coordinates.Variation.conclusion_of_closed_and_families
#print axioms ZilberPink.Coordinates.strongFiniteness_iff_image
#print axioms ZilberPink.Coordinates.Variation.imageConclusion_curve_low_rank_smooth

open ZilberPink ZilberPink.Coordinates in
example {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r) (hs : M.Smooth)
    (ht : V.ClosedTransported) : Geometry V :=
  V.geometry_of_closed hs ht

open ZilberPink ZilberPink.Coordinates in
example {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r) (hs : M.Smooth)
    (hc : ∀ (s : ℕ) (W : Variation M s), W.weight = 0 → W.HasBoundedComponents)
    (hf : ∀ Y : Subvariety X, Nonempty (ComparisonFamily V (Y : Set X)))
    (z : X) {A : Set X} (hA : IsClosed A) : V.ImageLocusConclusion z A :=
  V.imageConclusion_of_comparison_families hs hc hf z hA

open ZilberPink ZilberPink.Coordinates in
example {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r) (hs : M.Smooth) (ht : V.ClosedTransported)
    (ha : V.data.a (whole X) ≤ 1) (z : X) {A : Set X} (hA : IsClosed A) :
    V.ImageLocusConclusion z A :=
  V.imageConclusion_domain_le_one hs ht ha z hA

open ZilberPink ZilberPink.Coordinates in
example {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r)
    (hd : sdim (whole X) ≤ 1) (hc : AnalyticCover M Set.univ) (z : X)
    {A : Set X} (hA : IsClosed A) :
    V.ImageLocusConclusion z A ↔ {x | V.pointOrbitRank x + 2 ≤ V.data.a (whole X)}.Finite :=
  V.imageConclusion_curve_iff hd hc z hA

#check ZilberPink.Coordinates.Variation.optima_eq_maximalMembers_of_componentOrbitSpread
#check ZilberPink.Coordinates.Variation.imageNumerical_eq_empty_of_orbitSpread
#check ZilberPink.Coordinates.Variation.imageConclusion_curve_iff
open ZilberPink ZilberPink.Coordinates in
example {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r) (hs : M.Smooth)
    (hc : ∀ m k, (V.tensorVariation m k).HasBoundedComponents)
    (hf : ∀ Y : Subvariety X, Nonempty (ComparisonFamily V (Y : Set X)))
    (z : X) {A : Set X} (hA : IsClosed A) : V.ImageLocusConclusion z A :=
  V.imageConclusion_of_tensor_components hs hc hf z hA

open ZilberPink ZilberPink.Coordinates in
example {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r) (hw : V.weight = 0)
    (hs : M.Smooth) (hd : sdim (whole X) = 1) (hp : M.Projective) :
    V.HasBoundedComponents :=
  V.boundedComponents_of_projective_curve hw hs hd hp

open ZilberPink ZilberPink.Coordinates in
example {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r) (hs : M.Smooth)
    (hd : sdim (whole X) ≤ 1) (hr : r ≤ 3) {z : X}
    {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ)
    {T : Set (FlagQuotient V.label Γ)} (hA : IsClosed (V.chosenPeriodMap hΓ ⁻¹' T))
    (hn : V.chosenPeriodMap hΓ ⁻¹' T ≠ Set.univ) : V.ChosenConclusion hΓ T :=
  V.chosenConclusion_curve_low_rank hΓ hs hd hr hA hn

#print ZilberPink.Coordinates.Variation.ChosenConclusion
#check ZilberPink.Coordinates.Variation.chosenConclusion_of_factorization
#check ZilberPink.Coordinates.Variation.t2Space_polarizedMonodromy
#check ZilberPink.Coordinates.Variation.boundedComponents_iff_closedClassImages
#check ZilberPink.Coordinates.Variation.imageConclusion_curve_iff_finite_optima
#check ZilberPink.Coordinates.Variation.GraphEstimates.basisCost_polynomial
#print axioms ZilberPink.Coordinates.Variation.boundedComponents_of_projective_curve
#print axioms ZilberPink.Coordinates.Variation.chosenConclusion_curve_low_rank
open ZilberPink ZilberPink.Coordinates in
example {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r) (hs : M.Smooth)
    (ht : V.ClosedTransported) (z : X) {A : Set X} (ha : IsClosed A)
    (hf : ∀ Y ∈ V.comparisonLoci A, Nonempty (ComparisonFamily V (Y : Set X))) :
    V.ImageLocusConclusion z A :=
  V.imageConclusion_of_comparisonLoci hs ht z ha hf

#print ZilberPink.Coordinates.Variation.comparisonLoci
#print ZilberPink.Coordinates.Variation.PassesComponentTest
#check ZilberPink.Coordinates.strongFiniteness_of_restrictedFamilies
#check ZilberPink.Coordinates.Variation.chosenConclusion_of_comparisonLoci
#check ZilberPink.Coordinates.Variation.graphEstimates_of_componentSpread
#check ZilberPink.Coordinates.Variation.graphEstimates_iff_of_curve
#check ZilberPink.Coordinates.Variation.GraphEstimates.comparisonFamily
#check ZilberPink.Coordinates.Variation.comparisonFamily_point
#check ZilberPink.Coordinates.Variation.comparisonFamilies_curve_low_rank
#check ZilberPink.Coordinates.AlgebraicSlope.not_ordinaryInput
#check ZilberPink.Coordinates.AlgebraicSlope.not_hasRepresentatives
#check ZilberPink.Coordinates.AlgebraicSlope.affine_line_obstruction
#print axioms ZilberPink.Coordinates.strongFiniteness_of_restrictedFamilies
#print axioms ZilberPink.Coordinates.AlgebraicSlope.affine_line_obstruction
#print ZilberPink.Coordinates.ComparisonInputs
#check ZilberPink.Coordinates.ProjectiveModel.RegularSheet.fiber_rank_bound
#check ZilberPink.Coordinates.ProjectiveModel.exists_generic_submersion
#check ZilberPink.Coordinates.Variation.exists_joint_ranks_of_cover
#check ZilberPink.Coordinates.RationalGroup.lower_grade_mem_iff
#check ZilberPink.Coordinates.Variation.exists_orbit_equations
#check ZilberPink.Coordinates.Variation.inequalities_of_closed
#check ZilberPink.Coordinates.Variation.GraphEstimates.strict_enlargement
#check ZilberPink.Coordinates.Variation.imageConclusion_of_finite_optima
#check ZilberPink.Coordinates.Variation.imageConclusion_of_comparison_families
#check ZilberPink.Coordinates.strongFiniteness_of_comparisonInputs
#print axioms ZilberPink.Coordinates.Variation.geometry_of_closed
#print axioms ZilberPink.Coordinates.strongFiniteness_of_comparisonInputs

open ZilberPink ZilberPink.Coordinates in
example (F : Finset ℂ) (r : ℕ) (V : Variation (AffineLine.model F) r)
    (hr : r ≤ 3) (A : Set (AffineLine.Space F)) (hA : IsClosed A) :
    LocusConclusion V.data A :=
  AffineLine.conclusion_low_rank F V hr A hA

open ZilberPink.Chow in
example {P : Type} (T : Presentation P) (n : ℕ) : (heightBounded T n).Finite :=
  heightBounded_finite T n

open ZilberPink ZilberPink.Coordinates in
example {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r)
    (hs : M.Smooth) (hd : sdim (whole X) = 1)
    (hc : M.ClassicallyConnected) (hp : M.Projective) (A : Set X) :
    LocusConclusion V.data A ↔ V.BoundedMaxima A :=
  V.conclusion_iff_of_projective_curve hs hd hc hp A

#print ZilberPink.Coordinates.StrongFiniteness
open ZilberPink ZilberPink.Coordinates in
example {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (h : M.StableOverAlgebraics) (Z : Subvariety X) :
    Z ≤ h.envelope Z ∧ Chow.DefinedOverAlgebraics M.chow (h.envelope Z : Set X) ∧
      ∀ Y : Subvariety X, Chow.DefinedOverAlgebraics M.chow (Y : Set X) →
        Z ≤ Y → h.envelope Z ≤ Y :=
  ⟨h.le_envelope Z, h.envelope_defined Z, fun _ hy hle => h.envelope_le hy hle⟩

open ZilberPink ZilberPink.Coordinates in
example {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r)
    (h : M.StableOverAlgebraics) (hs : M.Smooth) (A : Set X) (B H : Subvariety X → ℕ)
    (e : V.GraphEstimates h A B H) :
    (optima V.data.e (inside A)).Finite ∧
      ∀ Z ∈ optima V.data.e (inside A), Chow.DefinedOverAlgebraics M.chow (Z : Set X) :=
  e.finite_defined hs

open ZilberPink ZilberPink.Coordinates in
example {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r)
    (hr : r ≤ 3) {A : Set X} (hA : IsClosed A) :
    (optima V.data.e (inside A)).Finite :=
  V.finite_optima_low_rank hr hA

open ZilberPink ZilberPink.Coordinates in
example {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r)
    (h : M.StableOverAlgebraics) (hr : r ≤ 3) {A : Set X}
    (hA : Chow.DefinedOverAlgebraics M.chow A) :
    (optima V.data.e (inside A)).Finite ∧
      ∀ Z ∈ optima V.data.e (inside A), Chow.DefinedOverAlgebraics M.chow (Z : Set X) :=
  V.finite_defined_low_rank h hr hA

open ZilberPink ZilberPink.Coordinates in
example {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r) (Z : Subvariety X) :
    V.data.p Z ≤ sdim Z :=
  V.period_le_sdim Z

open ZilberPink ZilberPink.Coordinates in
example {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n : ℕ} (M : ProjectiveModel X n) (Z : Subvariety X) :
    ∃ D : Set X, IsClosed D ∧ ¬ (Z : Set X) ⊆ D ∧
      ∀ x ∈ (Z : Set X), x ∉ D → Nonempty (M.ImmersedPlot Z x (Order.height Z).toNat) :=
  M.generic_immersedPlot Z

open ZilberPink ZilberPink.Coordinates in
example {X : Type} [TopologicalSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r) :
    IsCoveringMap V.latticeCore.proj :=
  V.lattice_isCoveringMap

open ZilberPink ZilberPink.Coordinates in
example {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r) (hs : M.Smooth)
    {x : X} (γ : Path (M.point x) (M.point x)) (hx : V.dimPointLie x = V.data.g (whole X)) :
    (V.transportChange γ).act '' V.markedGroup x x = V.markedGroup x x :=
  V.monodromy_normalizes hs γ hx

#print ZilberPink.Coordinates.LatticeAtlas
#print ZilberPink.Coordinates.LatticeAtlas.PointData
#print ZilberPink.Coordinates.LatticeAtlas.LocalHodgeData
#check ZilberPink.Coordinates.LatticeAtlas.totalHomeomorph
#check ZilberPink.Coordinates.LatticeAtlas.totalHomeomorph_monodromy
#check ZilberPink.Coordinates.strongFiniteness_iff_localLattice
#check ZilberPink.Coordinates.Variation.generic_containment_by_path
#check ZilberPink.Coordinates.Variation.special_iff_no_path_equivalence
#check ZilberPink.Coordinates.Variation.group_inclusion_along
#check ZilberPink.Coordinates.RationalGroup.orbitRank_isGreatest
#check ZilberPink.Coordinates.RationalGroup.real_lie_iff_arc
#check ZilberPink.Coordinates.real_orbit_rank
#check ZilberPink.Coordinates.Variation.exists_ball_period_rank
#check ZilberPink.Coordinates.Variation.exists_joint_ranks_avoiding
#print axioms ZilberPink.Coordinates.strongFiniteness_iff_localLattice
#print axioms ZilberPink.Coordinates.Variation.exists_joint_ranks_avoiding
#print axioms ZilberPink.Coordinates.Variation.monodromy_normalizes

open ZilberPink ZilberPink.Coordinates in
example {d n : ℕ} {F : Vec d → Vec n} {U : Set (Vec d)}
    (ho : IsOpen U) (ha : AnalyticOnNhd ℂ F U) : SectionCover F U (F '' U) :=
  analytic_sectionCover ho ha

open ZilberPink ZilberPink.Coordinates in
example {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r)
    (Z : Subvariety X) (D : DominatingModel M (Z : Set X)) :
    V.modelPeriodRank D = V.data.p Z :=
  V.modelPeriodRank_eq D

open ZilberPink ZilberPink.Coordinates in
example {r : ℕ} {G : Set (Mat r)} {w : ℤ} {a : Fin r → ℤ}
    {Q : Matrix (Fin r) (Fin r) ℚ} {B : Mat r}
    (hG : RationalGroup G) (hB : Polarized w a Q B) (hT : hodgeTorus w a B ⊆ G) :
    IsGreatest (orbitGermRanks a (realIdentityGroup G) B)
      (Filtered.rank (parabolicSpace a B) (lieSpace hG)) :=
  hG.realOrbitRank_isGreatest hB hT

open ZilberPink ZilberPink.Coordinates in
example {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r) (hs : M.Smooth)
    (hd : ∀ Y : Subvariety X, Nonempty (DominatingModel M (Y : Set X)))
    (hc : ∀ (s : ℕ) (W : Variation M s), W.weight = 0 → W.HasBoundedPresentation)
    (hb : V.RegularBranchBounds)
    (hf : ∀ Y : Subvariety X, Nonempty (ComparisonFamily V (Y : Set X)))
    {A : Set X} (hA : IsClosed A) : LocusConclusion V.data A :=
  V.conclusion_of_regular_comparisons hs hd hc hb hf hA

#print ZilberPink.Coordinates.realIdentityGroup
#print ZilberPink.Coordinates.orbitGermRanks
#print ZilberPink.Coordinates.SectionCover
#print ZilberPink.Coordinates.Variation.JointRanksAt
#print ZilberPink.Coordinates.Variation.RegularBranchBounds
#check ZilberPink.Coordinates.Variation.domain_realOrbit_of_max_group
#check ZilberPink.Coordinates.Variation.exists_polarized_orbit_germ
#check ZilberPink.Coordinates.ProjectiveModel.frequently_plot_lift
#check ZilberPink.Coordinates.Variation.modelVariation_ranks
#check ZilberPink.Coordinates.Variation.exists_joint_ranks_of_model
#check ZilberPink.Coordinates.Variation.very_general_group
#check ZilberPink.Coordinates.Variation.exists_regular_isolated
#check ZilberPink.Coordinates.Variation.conclusion_of_regular_comparisons
#print axioms ZilberPink.Coordinates.Variation.exists_polarized_orbit_germ
#print axioms ZilberPink.Coordinates.Variation.modelVariation_ranks
#print axioms ZilberPink.Coordinates.Variation.conclusion_of_regular_comparisons

open ZilberPink ZilberPink.Coordinates in
example {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r) [PathConnectedSpace M.Points]
    (Z : Subvariety X) (z : X) :
    IsGreatest (flagGermRanks V.label (V.periodImage Z z)) (V.data.p Z) :=
  V.periodImage_isGreatest Z z

open ZilberPink ZilberPink.Coordinates in
example (F : Finset ℂ) (r : ℕ) (V : Variation (AffineLine.model F) r)
    (hr : r ≤ 3) (z : AffineLine.Space F) (A : Set (AffineLine.Space F)) (ha : IsClosed A) :
    V.ImageLocusConclusion z A :=
  AffineLine.imageConclusion_low_rank F V hr z ha

#print ZilberPink.Coordinates.Variation.periodImage
#print ZilberPink.Coordinates.Variation.GenericByPaths
#print ZilberPink.Coordinates.Variation.pathSpecial
#print ZilberPink.Coordinates.Variation.imageDefect
#print ZilberPink.Coordinates.Variation.imageNumerical
#print ZilberPink.Coordinates.Variation.ImageLocusConclusion
#check ZilberPink.Coordinates.Variation.periodMap_eq_class
#check ZilberPink.Coordinates.Variation.preimage_periodMap_image
#check ZilberPink.Coordinates.Variation.countable_period_pieces
#check ZilberPink.Coordinates.Variation.imageRank_isGreatest
#check ZilberPink.Coordinates.Variation.imageLocusConclusion_iff
#check ZilberPink.Coordinates.Variation.imageConclusion_of_regular_comparisons
#check ZilberPink.Coordinates.Variation.imageConclusion_low_rank_curve
#check ZilberPink.Coordinates.Variation.imageConclusion_iff_of_projective_curve
#print axioms ZilberPink.Coordinates.Variation.imageConclusion_of_regular_comparisons
#print axioms ZilberPink.Coordinates.AffineLine.imageConclusion_low_rank

#print ZilberPink.Coordinates.ProjectiveModel.ImmersedPlot
#print ZilberPink.Coordinates.BaseDeRham
#print ZilberPink.Coordinates.Variation.ArithmeticPatch
#print ZilberPink.Coordinates.Variation.ArithmeticPatch.HasRepresentatives
#check ZilberPink.Coordinates.Variation.ArithmeticPatch.frequently_source
open ZilberPink ZilberPink.Coordinates in
example {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r) (hs : M.Smooth)
    (hM : M.StableOverAlgebraics) (Z : Subvariety X) {A : Set X}
    (hA : Chow.DefinedOverAlgebraics M.chow A) (hz : Z ∈ optima V.data.e (inside A))
    (ht : V.ClosedTensorOrbits ∨ sdim (hM.envelope Z) ≤ 1)
    {E : Set X} (hE : IsClosed E) (hZ : ¬ (Z : Set X) ⊆ E)
    (hD : ∀ x ∈ (Z : Set X), x ∉ E → ∃ (s : ℕ) (L : M.ImmersedPlot (whole X) x s)
      (D : V.ArithmeticPatch L), D.HasRepresentatives hM Z) :
    Chow.DefinedOverAlgebraics M.chow (Z : Set X) :=
  Variation.optimum_defined_of_patches hM Z hs hA hz ht hE hZ hD

#print ZilberPink.Coordinates.Variation.MarkedDescentInput
#check ZilberPink.Coordinates.Variation.near_markedGroup_of_tensorOrbits
#check ZilberPink.Coordinates.Variation.marked_descent_of_tensorOrbits
#check ZilberPink.Coordinates.Variation.sheets_of_curve_envelope
#check ZilberPink.Coordinates.Variation.optimum_defined_of_patches_curve
#print axioms ZilberPink.Coordinates.Variation.marked_descent_of_tensorOrbits
#check ZilberPink.Coordinates.Variation.optimum_defined_of_patches
#check ZilberPink.Coordinates.Variation.ArithmeticPatch.hasRepresentatives_iff_transcendental_constant
#check ZilberPink.Coordinates.WeightTwoLine.affineLine_obstruction
#check ZilberPink.Coordinates.WeightTwoLine.affineLine_comparisons
#check ZilberPink.Arithmetic.TraceData.ofDense
#check ZilberPink.Arithmetic.matrix_trace_separates
#print axioms ZilberPink.Coordinates.Variation.optimum_defined_of_patches
#print axioms ZilberPink.Coordinates.ProjectiveModel.generic_immersedPlot
#print axioms ZilberPink.Coordinates.WeightTwoLine.affineLine_comparisons

open ZilberPink ZilberPink.Coordinates in
example {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (h : M.StableOverAlgebraics) {A : Set X} (hA : Chow.DefinedOverAlgebraics M.chow A)
    {x : X} (hx : x ∈ A) {j : Fin n} (hj : M.rep x j ≠ 0)
    {U : Set (Vec n)} (hU : U ∈ nhds (M.chart j x)) :
    ∃ y ∈ A, M.rep y j ≠ 0 ∧ M.chart j y ∈ U ∧ M.AlgebraicPoint y :=
  h.exists_algebraicPoint_in_chart hA hx hj hU

open ZilberPink ZilberPink.Coordinates in
example {n : ℕ} (x : Vec n) : ∃ (d : ℕ) (c : Specialization.Chart x d), c.Regular :=
  Specialization.exists_regular_chart x

#print ZilberPink.Coordinates.DeRhamComparison
#print ZilberPink.Coordinates.Variation.FrameChart.Source
#print ZilberPink.Coordinates.Variation.MarkedGraph.Representative
#check ZilberPink.Coordinates.Variation.FrameChart.ordinaryInput_of_deRham
#check ZilberPink.Coordinates.ProjectiveModel.StableOverAlgebraics.dense_graph_points_of_immersion
#check ZilberPink.Coordinates.Variation.optima_eq_maximalMembers_low_rank
#print axioms ZilberPink.Coordinates.Variation.finite_optima_low_rank
#print axioms ZilberPink.Coordinates.Variation.FrameChart.ordinaryInput_of_deRham

#print ZilberPink.Coordinates.ComparisonPresentations
#print ZilberPink.Coordinates.ComparisonFamily
#print ZilberPink.Coordinates.ArithmeticPower
#print ZilberPink.Coordinates.Variation.GraphEstimates
#print ZilberPink.Coordinates.Variation.MarkedGraph.OrdinaryInput
#print ZilberPink.Coordinates.Variation.PrecisionInput
#print ZilberPink.Coordinates.Variation.MarkedGraph.DetectsFlag
#print ZilberPink.Coordinates.Variation.MarkedGraph.KernelLifts
#print ZilberPink.Coordinates.Variation.MarkedGraph.Lifts
#print ZilberPink.Coordinates.Variation.MarkedGraph
#print ZilberPink.Precision.Samples
#print ZilberPink.Precision.Gap
#print ZilberPink.Precision.Moderate
#print ZilberPink.Precision.Negligible
#check ZilberPink.Coordinates.strongFiniteness_of_comparisonPresentations
#print axioms ZilberPink.Coordinates.strongFiniteness_of_comparisonPresentations
#check ZilberPink.Coordinates.ArithmeticPower.uniform
#check ZilberPink.Coordinates.Variation.ComparisonGerm.rank
#check ZilberPink.Coordinates.Variation.GraphEstimates.finite_defined
#check ZilberPink.Coordinates.Variation.marked_lie_descent
#check ZilberPink.Coordinates.rationalCore_bracket_of_generic
#check ZilberPink.Coordinates.Variation.MarkedGraph.ordinary
#check ZilberPink.Coordinates.Variation.PrecisionInput.comparison
#check ZilberPink.Precision.exists_graph_samples
#check ZilberPink.Precision.Samples.correct
#check ZilberPink.GridSampling.exists_in_polydisk

#check ZilberPink.Coordinates.strongFiniteness_of_obligations
#print ZilberPink.Coordinates.Obligations
#print ZilberPink.Coordinates.Geometry
#print ZilberPink.AmbientReduction
#print ZilberPink.Chow.Estimates
#print ZilberPink.Chow.Controls
#check ZilberPink.Chow.finite_of_cost
#print ZilberPink.Comparison
#print ZilberPink.FiberPower.Laws
#print axioms ZilberPink.Coordinates.strongFiniteness_of_obligations

#check ZilberPink.Coordinates.strongFiniteness_of_inputs
#print ZilberPink.Coordinates.Inputs
#print ZilberPink.Coordinates.AnalyticCover
#print ZilberPink.Coordinates.Variation.ClosedTransported
#print ZilberPink.Coordinates.Variation.HasLocalBounds
#print ZilberPink.Coordinates.Variation.LocalBounds
#print ZilberPink.Germs.Branch
#check ZilberPink.Coordinates.fromCover
#print axioms ZilberPink.Coordinates.strongFiniteness_of_inputs

#check ZilberPink.Coordinates.Variation.periodTest_iff_all_frames
#check ZilberPink.Coordinates.Variation.period_isGreatest
#check ZilberPink.Coordinates.Variation.period_le_source
#check ZilberPink.Coordinates.Tensor.exists_detector
#check ZilberPink.Coordinates.Variation.period_le_domain
#check ZilberPink.Coordinates.Variation.domain_eq_of_analyticCover
#check ZilberPink.Coordinates.pointGroup_le_of_flag_orbit
#check ZilberPink.Coordinates.Variation.dense_isolated
#check ZilberPink.Coordinates.Variation.geometry_of_localBounds
#check ZilberPink.Coordinates.conclusion_period_zero
#check ZilberPink.Coordinates.numerical_empty_of_full
#check ZilberPink.Coordinates.AffineLine.conclusion_rank_two
#print axioms ZilberPink.Coordinates.AffineLine.conclusion_rank_two

#check ZilberPink.Coordinates.Tensor.exists_lineDetector
#check ZilberPink.Coordinates.Tensor.LineDetector.containment_iff
#check ZilberPink.Coordinates.Variation.transported_eq_orbitLocus
#check ZilberPink.Coordinates.Variation.balanced_detector
#check ZilberPink.Coordinates.weil_posDef
#check ZilberPink.Coordinates.Variation.finite_balanced_near
#check ZilberPink.Coordinates.Variation.analytic_transported
#check ZilberPink.Coordinates.ProjectiveModel.PlotAnalyticSet.local_equations
#check ZilberPink.Coordinates.ProjectiveModel.SmoothOfDim.analyticCover
#check ZilberPink.Coordinates.Variation.closedTransported_of_compact_curve
#check ZilberPink.Coordinates.Variation.closedTransported_of_compactification
#check ZilberPink.Coordinates.Variation.domain_le_one_low_rank
#check ZilberPink.Coordinates.conclusion_curve_of_reduction
#check ZilberPink.Coordinates.conclusion_closed_period_zero
#check ZilberPink.Coordinates.conclusion_low_rank_curve
#check ZilberPink.Coordinates.AffineLine.conclusion_low_rank
#print axioms ZilberPink.Coordinates.AffineLine.conclusion_low_rank
#print ZilberPink.Coordinates.Variation.ClosedTensorOrbits

#check ZilberPink.Coordinates.strongFiniteness_of_presentations
#print ZilberPink.Coordinates.Presentations
#print ZilberPink.Coordinates.DominatingModel
#print ZilberPink.Coordinates.Variation.BoundedPresentation
#print ZilberPink.Coordinates.Variation.HasBoundedComponents
#print ZilberPink.Coordinates.Variation.RemainingBranches
#print axioms ZilberPink.Coordinates.strongFiniteness_of_presentations
#check ZilberPink.Coordinates.Variation.tensorVariation
#check ZilberPink.Coordinates.Variation.orbitLocus_eq_image
#check ZilberPink.Coordinates.Variation.closedTransported_of_weight_zero
#check ZilberPink.Coordinates.Variation.label_eq_iff_integral_conjugacy
#check ZilberPink.Coordinates.Variation.compatibleRanks_of_analyticCover
#check ZilberPink.Coordinates.Variation.domain_eq_iff_group_eq
#check ZilberPink.Coordinates.Variation.domain_lt_of_special
#check ZilberPink.Coordinates.Variation.special_iff_maximal_transported
#check ZilberPink.Coordinates.Variation.geometry_of_dim_le_one
#check ZilberPink.Coordinates.Variation.countable_special
#check ZilberPink.Coordinates.AffineLine.countable_special
#check ZilberPink.Coordinates.ProjectiveModel.isClosed_of_described
#print ZilberPink.Chow.DefinedOverAlgebraics
#check ZilberPink.Chow.described_iff_definedOverAlgebraics
#check ZilberPink.Chow.exists_numberField_polynomial
#check ZilberPink.ProjectiveHeight.exists_denominator
#check ZilberPink.HeightBox.mem_scalars_of_height
#check ZilberPink.Chow.bounded_of_logHeight
#print ZilberPink.Chow.heightBounded
#check ZilberPink.Chow.controls_of_polynomial_height
#check ZilberPink.Chow.height_estimates_iff
#check ZilberPink.Chow.tangents_iff_rank
#check ZilberPink.Chow.estimates_iff
#check ZilberPink.Chow.exists_free_estimates_iff
#print ZilberPink.Coordinates.Variation.smallDetector
#print ZilberPink.Coordinates.Variation.BoundedMaxima
#check ZilberPink.Coordinates.Variation.finite_small_special
#check ZilberPink.Coordinates.Variation.conclusion_iff_of_boundedComponents
#check ZilberPink.Coordinates.Variation.conclusion_iff_of_projective_curve
#check ZilberPink.Coordinates.strongFiniteness_iff_maximalDetectorBound
#print ZilberPink.Coordinates.MaximalDetectorBound

#check ZilberPink.Coordinates.conclusion_rank_one
#check ZilberPink.Coordinates.constant_conclusion
#check ZilberPink.Coordinates.conclusion_rank_two_curve
#check ZilberPink.Coordinates.Variation.chart_domain_test
#check ZilberPink.Coordinates.conclusion_of_rational_markings
#check ZilberPink.exists_comparison_iff_finite
#check ZilberPink.FlagRank.algebraic_of_image_comparison
#check ZilberPink.Entropy.differing_digit_entropy
#print ZilberPink.Energy.FamilyData
#check ZilberPink.Trace.discrepancy_and_orbit_bound
#check ZilberPink.Energy.eventual_character_lifting
#check ZilberPink.Arithmetic.TraceData.invariant_lattice
#check ZilberPink.Scalar.algebraic_of_weight_comparison
#check ZilberPink.FiberPower.uniform_fiber_optima
#check ZilberPink.Fixed.retained_quotient
#check ZilberPink.OrbitDescent.configurationRatios_iff_algebraic
#check ZilberPink.OrbitDescent.wedgeComparison_iff
#check ZilberPink.OrbitDescent.exists_algebraic_diagram
#check ZilberPink.OrbitDescent.Jet.rational_jet_line
#check ZilberPink.OrbitDescent.Jet.section_iff_jets
#check ZilberPink.OrbitDescent.Jet.germ_map_of_comparison
#check ZilberPink.OrbitDescent.Spread.System.invariant_iff_model
#check ZilberPink.Separation.Curve.TangentFrame.exists_separatedOn_closure
#check ZilberPink.Separation.FollowsRational.multiplicityBound
#check ZilberPink.Coordinates.Variation.MonodromySplit.rational_orbit_iff_square
#check ZilberPink.Coordinates.Variation.MonodromySplit.padic_orbit_iff_geometric
#check ZilberPink.Coordinates.Variation.MonodromySplit.BettiSquareExtension.absolute_weight_zero

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let root := `ZilberPink
  let allow := #[``propext, ``Quot.sound, ``Classical.choice]
  let mods := env.header.moduleNames
  let mut checked := 0
  let mut proofs := 0
  let mut found := #[]
  for i in [:mods.size] do
    let modName := mods[i]!
    if root.isPrefixOf modName then
      found := found.push modName
      for name in env.header.moduleData[i]!.constNames do
        let some info := env.find? name | throwError "Missing declaration {name}"
        if info.isUnsafe then
          throwError "Unsafe declaration {name}"
        if let .axiomInfo _ := info then
          throwError "Axiom declared in {modName}: {name}"
        let axs ← collectAxioms name
        for ax in axs do
          unless allow.contains ax do
            throwError "Forbidden axiom {ax} in {name}"
        checked := checked + 1
        if let .thmInfo _ := info then
          proofs := proofs + 1
  unless found.contains root && proofs > 0 do
    throwError "No project proof library was audited"
  let mut sources := #[root]
  for file in (← System.FilePath.walkDir "ZilberPink") do
    if file.extension == some "lean" then
      let path := (file.toString.dropEnd 5).toString
      let n := ((path.replace "/" ".").replace "\\" ".").toName
      sources := sources.push n
      unless found.contains n do
        throwError "Source module {n} was not imported. Add it to ZilberPink.lean."
  for name in found do
    unless sources.contains name do
      throwError "Imported project module {name} has no source file"
    logInfo m!"Audited module {name}"
  logInfo m!"Checked {checked} declarations including {proofs} theorem declarations."
  logInfo "Transitive axiom allowlist: propext, Quot.sound, Classical.choice."
