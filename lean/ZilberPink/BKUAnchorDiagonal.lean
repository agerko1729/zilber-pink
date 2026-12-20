import ZilberPink.OwnEnvelopeDimension
import ZilberPink.TRFrozen
import ZilberPink.BKUAnchorProjection

/-!
# The diagonal in the ordinary joint power of one variation
-/

namespace ZilberPink.Coordinates.OwnEnvelope

open Function Set Filter
open scoped Topology
noncomputable section

open ModelObj WeightedVariation
variable {B : ModelObj} {w : ℤ}

def diagonal (B : ModelObj) : (n : ℕ) → B.X → (origin.power B n).X
  | 0, _ => Classical.arbitrary origin.X
  | n+1, y => ⟨diagonal B n y,y⟩

theorem diagonal_regular (B : ModelObj) (n : ℕ) : B.M.RegularInCharts (origin.power B n).M (diagonal B n) := by
  induction n with
  | zero => exact B.M.regular_const origin.M _
  | succ n ih => exact ih.segreMk B.M.regular_id

theorem slot_diagonal (n : ℕ) (i : Fin n) (y : B.X) : origin.slot B n i (diagonal B n y) = y := by
  induction n with
  | zero => exact i.elim0
  | succ n ih => exact Fin.cases rfl (fun j => ih j) i

theorem diagonal_act (hb : B.M.StableOverAlgebraics) (n : ℕ) (σ : ArithmeticAut) (y : B.X) :
    diagonal B n (hb.act σ y) = (origin.power_stable B origin_stable hb n).act σ (diagonal B n y) := by
  induction n with
  | zero => exact Subsingleton.elim (α:=origin.X) _ _
  | succ n ih =>
    exact (congrArg (fun t : (origin.power B n).X => ProjectiveModel.Product.mk t (hb.act σ y)) ih).trans
      ((origin.power B n).M.act_segre B.M (origin.power_stable B origin_stable hb n) hb σ (diagonal B (n+1) y)).symm

theorem represents_diagonal (W : WeightedVariation B.M w) (n : ℕ) :
    W.V.LocalHodgeRepresentation ((origin.joint B W n).V.pullback (diagonal_regular B n)) := by
  let h := diagonal_regular B n
  change W.V.LocalHodgeRepresentation (pullback h (sum (origin.slotList B W n))).V
  rw [pullback_sum]
  apply representation_sum
  intro U hU
  obtain ⟨_,ht,rfl⟩ := List.mem_map.mp hU
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp ht
  change W.V.LocalHodgeRepresentation ((W.V.pullback (origin.slot_regular B n j)).pullback h)
  rw [W.V.pullback_comp_eq (A:=B) (B:=origin.power B n) _ h B.M.regular_id (funext (slot_diagonal n j))]
  exact Variation.LocalHodgeRepresentation.refl W.V

end
end ZilberPink.Coordinates.OwnEnvelope
