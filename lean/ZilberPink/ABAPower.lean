import ZilberPink.ABAProduct
import ZilberPink.SPJointPowers

/-!
# Full infinitesimal monodromy on every ordered power

The initial parameter carries no variation. Each further
slot contributes an independent monodromy action.
-/

namespace ZilberPink.Coordinates.ModelObj

open WeightedVariation

variable (D B : ModelObj) {w : ℤ} (W : WeightedVariation B.M w)

theorem slotList_succ (i : ℕ) :
    D.slotList B W (i + 1) =
      pullback ((D.power B i).M.regular_snd B.M) W ::
        (D.slotList B W i).map (pullback ((D.power B i).M.regular_fst B.M)) := by
  unfold slotList
  rw [← List.ofFn_eq_map, List.ofFn_succ, List.ofFn_eq_map, List.map_map]
  rfl

theorem joint_succ (i : ℕ) :
    D.joint B W (i + 1) =
      (pullback ((D.power B i).M.regular_snd B.M) W).plus
        (pullback ((D.power B i).M.regular_fst B.M) (D.joint B W i)) := by
  unfold joint
  rw [slotList_succ, pullback_sum]
  rfl

theorem joint_fullMonodromyLie {z : B.X} (h : W.V.FullMonodromyLie B.smooth z)
    (i : ℕ) (x : (D.power B i).X) :
    (D.joint B W i).V.FullMonodromyLie (D.power B i).smooth x := by
  induction i with
  | zero => exact Variation.fullMonodromyLie_rank_zero (emptyVariation D.M w) D.smooth x
  | succ i ih =>
    rw [joint_succ]
    exact (D.joint B W i).V.productSum_fullMonodromyLie W.V
      (W.weight.trans (D.joint B W i).weight.symm) (ih x.fst) h x

end ZilberPink.Coordinates.ModelObj
