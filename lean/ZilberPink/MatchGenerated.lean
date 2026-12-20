import ZilberPink.MatchMoving

/-!
# Closure of power comparisons under sums and local representations
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open PairGain WeightedVariation ModelObj
namespace ShortPower

variable {A B : ModelObj} {w : ℤ}

open SpinSweep MovingField

variable {r s : ℕ} {V : Variation A.M r} {T : Variation A.M s}
  {E : WeightedVariation B.M 0} {z : A.X}

/-- The comparison is needed only for the moving adjoint. -/
def MovingMatch (V : Variation A.M r) (E : WeightedVariation B.M 0) : Prop :=
  ∃ (x : A.X) (D : V.MonodromySplit A.smooth x), Matches D.moving.weighted E

theorem MovingMatch.of_split {U : WeightedVariation A.M w} {R C : WeightedVariation A.M 0}
    (hp : Preserves U (R.plus C)) (hc : C.V.data.p (whole A.X) = 0)
    (hm : Matches R E) (hr : U.V.LocalHodgeRepresentation V) (D : V.MonodromySplit A.smooth z) :
    Matches D.moving.weighted E :=
  hm.full hp hc (hr.trans (V.endSubsystem_representation A.smooth z D.moving)) D.fullLie

theorem MovingMatch.for_representation (h : MovingMatch V E) (hr : V.LocalHodgeRepresentation T)
    (D : T.MonodromySplit A.smooth z) : Matches D.moving.weighted E := by
  obtain ⟨x,G,hm⟩ := h
  let U : WeightedVariation A.M V.weight := ⟨r,V,rfl⟩
  have he : Preserves U (G.moving.weighted.plus G.fixed.weighted) := Preserves.joint (U:=U) G
  exact of_split he G.zero hm hr D

theorem MovingMatch.representation (h : MovingMatch V E) (hr : V.LocalHodgeRepresentation T) :
    MovingMatch T E := by
  let z := Classical.arbitrary A.X
  obtain ⟨D⟩ := T.exists_monodromySplit_smooth A.smooth z
  exact ⟨z,D,h.for_representation hr D⟩

theorem Test.of_movingMatch {d : ℕ} (h : Test d E) (hm : MovingMatch V E)
    (hp : V.data.p (whole A.X) ≤ d) : V.FiniteOptima := by
  obtain ⟨_,D,hD⟩ := hm
  exact h.finite_moving D hp hD

end ShortPower
end
end ZilberPink.Coordinates
