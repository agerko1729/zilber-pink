import ZilberPink.MatchPower
import ZilberPink.AAJRank
import ZilberPink.MovingFieldRank
import ZilberPink.MatchingTensorRank

/-!
# Changing weight in a pointwise orbit comparison
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open PairGain WeightedVariation ModelObj
namespace ShortPower

variable {A B : ModelObj} {w : ℤ}

variable (D : ModelObj) (W : WeightedVariation B.M w) (k : ℕ)

open MovingField

theorem represents_endPower :
    (D.joint B W k).V.LocalHodgeRepresentation (D.joint B (adjoint W) k).V := by
  unfold ModelObj.joint slotList
  rw [←List.ofFn_eq_map,←List.ofFn_eq_map]
  exact representation_ofFn W.V.representation_endomorphisms _

theorem rank_endPower (y : (D.power B k).X) :
    (D.joint B W k).V.pointOrbitRank y = (D.joint B (adjoint W) k).V.pointOrbitRank y := by
  unfold ModelObj.joint slotList
  rw [←List.ofFn_eq_map,←List.ofFn_eq_map]
  exact point_rank_ofFn W.V.representation_endomorphisms (fun x => (W.V.endomorphisms_pointOrbitRank x).symm) _ y

/-- Only a representation at this one source fiber is required.
No equality of ranks on the source side is assumed. -/
theorem represented_match {U : WeightedVariation A.M w} (V : WeightedVariation A.M 0)
    {x : A.X} {y : (D.power B k).X} (hm : U.OrbitMatch (D.joint B W k) x y)
    {φ : Mat U.r → Mat V.r} (hr : U.V.ChartRepresentation V.V x x φ x) :
    ∃ j : ℕ, (j:ℤ) ≤ V.V.pointOrbitRank x ∧ ∃ u, V.OrbitMatch (origin.joint B (adjoint W) j) x u :=
  compress_power V (adjoint W) (orbitMatch_of_represented_match V _ hm hr
    (represents_endPower D W k) (rank_endPower D W k y))

end ShortPower
end
end ZilberPink.Coordinates
