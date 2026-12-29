import ZilberPink.ModularCusp.Example
import ZilberPink.PureVariations.Conjecture
import ZilberPink.HodgeClasses.Degrees
import ZilberPink.HodgeClasses.TensorAutomorphisms
import ZilberPink.Geometric.Diagonal
import ZilberPink.Geometric.Correspondences
import ZilberPink.HodgeTensors.Domains
import ZilberPink.HodgeTensors.Subdomains
import ZilberPink.TernaryComparison.HodgeSections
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

/-! ## Classical variations and Hodge tensors -/

#print PureVariations.ClassicalBase
#print PureVariations.IsVariation
#print PureVariations.Polarizes
#print PureVariations.Griffiths
#print PureVariations.ProperFamily
#print PureVariations.HasFamily
#print PureVariations.Conjecture
#check PureVariations.isVariation_iff_integral
#print axioms PureVariations.isVariation_iff_integral
#check PureVariations.IsVariation.exists_localBases
#print axioms PureVariations.IsVariation.exists_localBases
#check PureVariations.exists_framed
#print axioms PureVariations.exists_framed
#check PureVariations.Framed.change_choices
#print axioms PureVariations.Framed.change_choices
#check PureVariations.HasFamily.unique
#print axioms PureVariations.HasFamily.unique
#check PureVariations.mem_family
#print axioms PureVariations.mem_family
#check PureVariations.conjecture_iff_bku
#print axioms PureVariations.conjecture_iff_bku
#check PureVariations.conjecture_iff_proper_levels
#print axioms PureVariations.conjecture_iff_proper_levels
#check PureVariations.conjecture_iff_fourth_orbits
#print axioms PureVariations.conjecture_iff_fourth_orbits
#check HodgeClasses.Mixed.isHodge_iff_tensorFiltration
#print axioms HodgeClasses.Mixed.isHodge_iff_tensorFiltration
#check HodgeClasses.pointGroup_eq_stabilizer
#print axioms HodgeClasses.pointGroup_eq_stabilizer
#check HodgeClasses.evaluation_standard
#print axioms HodgeClasses.evaluation_standard
#check HodgeClasses.evaluation_mul
#print axioms HodgeClasses.evaluation_mul
#check HodgeClasses.mem_pointGroup_iff_fixed
#print axioms HodgeClasses.mem_pointGroup_iff_fixed
#check HodgeClasses.generic_iff_hodgeLoci
#print axioms HodgeClasses.generic_iff_hodgeLoci
#check HodgeClasses.special_iff_hodgeComponent
#print axioms HodgeClasses.special_iff_hodgeComponent
#check HodgeClasses.special_iff_primalComponent
#print axioms HodgeClasses.special_iff_primalComponent
#check HodgeClasses.degree_by_pairing
#print axioms HodgeClasses.degree_by_pairing
#check HodgeClasses.iUnion_byPairing
#print axioms HodgeClasses.iUnion_byPairing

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
#print HodgeTensors.OrbitBound
#print HodgeTensors.FourthOrbitBound
#print HodgeTensors.FourthMember
#check BKU.conjecture_iff_fourth_orbits
#print axioms BKU.conjecture_iff_fourth_orbits
#check BKU.conjecture_iff_joint_tensors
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

#print HodgeTensors.integralForm
#print HodgeTensors.kernel
#print HodgeTensors.ShortFamily
#print HodgeTensors.OrdinaryFourth
#check HodgeTensors.fourth_quadratic
#print axioms HodgeTensors.fourth_quadratic
#check HodgeTensors.fourth_domain_of_exact
#check HodgeTensors.fourth_special_component
#check HodgeTensors.finite_exactPreimages
#check HodgeTensors.finite_exact_components
#check HodgeTensors.finite_short_special
#print HodgeTensors.intermediateIsometries
#check HodgeTensors.fourth_invariant
#print HodgeTensors.separated
#check HodgeTensors.degree_separated
#check HodgeTensors.denominator_of_family_exact
#print HodgeTensors.shortAtypical
#check HodgeTensors.degree_short_atypical
#check HodgeTensors.iUnion_shortAtypical
#print HodgeTensors.sourceByDomain
#print HodgeTensors.ShortDomain
#check HodgeTensors.rank_vector_eq_line
#check HodgeTensors.shortDomain_of_vector
#check HodgeTensors.degree_source_by_domain
#print axioms HodgeTensors.degree_source_by_domain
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
#print Correspondences.sharedRank
#check Correspondences.finite_shared_excess
#check Correspondences.finite_atypical_fixed_images
#print Correspondences.doubleDrops
#check Correspondences.finite_curve_correspondences
#print axioms Correspondences.finite_curve_correspondences
#check LinkCost.finite_end_curve_intersections
#print axioms LinkCost.finite_end_curve_intersections

/-! ## Rational three-dimensional ideals and selected finiteness cases -/

#print Variation.MonodromySplit.ClosedFiberRealization
#check Variation.MonodromySplit.closedFiber_of_ternary
#print axioms Variation.MonodromySplit.closedFiber_of_ternary
section
open Fuchsian.SpinSquare.Permuted
#print TernaryComparison.CompatibleGrades
#print CompatibleAt
#check compatibleAt_of_neat
#check principal_marks
#check PrincipalMark.pair_intermediate
#check PrincipalMark.pair_point
#check PrincipalMark.pair_tensor_fixed
#print axioms PrincipalMark.pair_intermediate
#print axioms PrincipalMark.pair_tensor_fixed
end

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
