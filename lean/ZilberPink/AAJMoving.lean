import ZilberPink.AAJFixed
import ZilberPink.AAJRank
import ZilberPink.MKAdjoint
import ZilberPink.MOFull
import ZilberPink.CurveCriterion
import ZilberPink.FFComposition

/-!
# Arithmetic optimality for the moving monodromy summand

Taking the moving adjoint changes the ranks and can change
the optimal subvarieties. Testing all powers is equivalent
before and after this operation on one stable base.
-/

namespace ZilberPink.Coordinates.ModelObj

open WeightedVariation

variable (B : ModelObj) (hB : B.M.StableOverAlgebraics) {w : ℤ} (V : WeightedVariation B.M w)
    {z : B.X} (D : V.V.MonodromySplit B.smooth z)

theorem moving_rank_le : D.s ≤ V.r * V.r := by
  have h := D.E.space.finrank_le
  rw [D.E.finrank_space] at h
  simpa using h

include hB in
theorem arithmeticJointFinite_iff_moving :
    B.ArithmeticJointFinite V ↔ B.ArithmeticJointFinite D.moving.weighted := by
  have hm := V.V.endSubsystem_representation B.smooth z D.moving
  have hc := V.V.endSubsystem_representation B.smooth z D.fixed
  have hj : V.V.LocalHodgeRepresentation D.joint.V := representation_pair hm hc
  have ha (x : B.X) : V.V.pointOrbitRank x = D.joint.V.pointOrbitRank x := by
    letI := B.M.t1
    rw [← V.V.domain_point x,← D.joint.V.domain_point x,D.orbit]
  refine ⟨B.arithmeticJointFinite_of_representation hB V D.moving.weighted hm,fun h => ?_⟩
  apply (B.arithmeticJointFinite_iff_of_point_rank hB V D.joint hj ha).mpr
  exact B.arithmeticJointFinite_plus_fixed hB D.moving.weighted D.fixed.weighted D.zero h

end ZilberPink.Coordinates.ModelObj
