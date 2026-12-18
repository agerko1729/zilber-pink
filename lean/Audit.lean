import Lean.Util.CollectAxioms
import ZilberPink

/-!
# Report the claim and reject undeclared trust dependencies

Keep the hypothesis records visible. A theorem with an extra premise
can have the same axiom list as an unconditional theorem.
-/

#print ZilberPink.Coordinates.StrongFiniteness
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
  for file in (← System.FilePath.walkDir "ZilberPink") do
    if file.extension == some "lean" then
      let path := (file.toString.dropEnd 5).toString
      let n := ((path.replace "/" ".").replace "\\" ".").toName
      unless found.contains n do
        throwError "Source module {n} was not imported. Add it to ZilberPink.lean."
  for name in found do
    logInfo m!"Audited module {name}"
  logInfo m!"Checked {checked} declarations including {proofs} theorem declarations."
  logInfo "Transitive axiom allowlist: propext, Quot.sound, Classical.choice."
