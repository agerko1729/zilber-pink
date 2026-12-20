import ZilberPink.PrimitiveMotionList
import ZilberPink.SpinSweepRanks
import ZilberPink.RationalPowerTraces

/-!
# The orbit dimensions of a full system are preserved when its adjoint splits
-/

namespace ZilberPink.Coordinates.IrreducibleFactors

open Function Set Filter
open scoped Topology
noncomputable section

open WeightedVariation SpinSweep
variable {B : ModelObj} {r : ℕ} {V : Variation B.M r} {z : B.X}

variable {w : ℤ} {U : WeightedVariation B.M w}

theorem moving (h : U.V.FullMonodromyLie B.smooth z) (D : U.V.MonodromySplit B.smooth z) :
    Preserves U D.moving.weighted :=
  ⟨U.V.endSubsystem_representation B.smooth z D.moving,congrFun (h.moving_orbit D).symm⟩

theorem partition (h : U.V.FullMonodromyLie B.smooth z) (D : U.V.LiePartition (A:=B) z) :
    Preserves U (D.first.weighted.plus D.second.weighted) := by
  have hl : U.V.LocalHodgeRepresentation (D.first.weighted.plus D.second.weighted).V :=
    representation_pair (U.V.endSubsystem_representation B.smooth z D.first)
      (U.V.endSubsystem_representation B.smooth z D.second)
  refine ⟨hl,fun Y => le_antisymm ?_ (hl.orbit_le Y)⟩
  obtain ⟨M⟩ := U.V.exists_monodromySplit_smooth B.smooth z
  have hi := M.loopInclusion_sum (A:=B) D.first D.second D.full
  have he := hi.equalLoopTraces_of_rank (D.ranks.trans M.rank_eq.symm)
  let W := D.first.weighted.plus D.second.weighted
  obtain ⟨F,hF⟩ := W.V.exists_loopMap_of_trace M.moving.variation z B.smooth (he z)
  rw [←h.moving_orbit M]
  exact hF.orbit_le_of_full (W.weight.trans M.moving.weighted.weight.symm) M.fullLie Y

end
end ZilberPink.Coordinates.IrreducibleFactors
