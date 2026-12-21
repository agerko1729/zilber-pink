import ZilberPink.BKUAnchorSaturation
import ZilberPink.BKUConstantGainProject

/-!
# Appending at a single ordinary power

Repeat slots to transfer the arithmetic test to the required
power. Then apply the fiber comparison at the previous tuple.
-/

namespace ZilberPink.Coordinates.RelativeExcess

open ModelObj Set
noncomputable section

variable {B : ModelObj} {w : ℤ} (hb : B.M.StableOverAlgebraics) (W : WeightedVariation B.M w)

/-- At all list lengths below n, finiteness on the single nth power
suffices to bound the exceptional optimal points. -/
theorem finite_no_increase_of_power {n : ℕ}
    (hf : CMSweep.ArithmeticCompetitors (S:=origin.power B n) (origin.joint B W n).V)
    (l : List B.X) (hl : l.length < n) :
    {x ∈ points W | value hb W (x :: l) ≤ value hb W l}.Finite := by
  have h := competitors_of_power hb W origin origin_stable (Nat.succ_pos l.length) (Nat.succ_le_of_lt hl) hf
  let A := origin.power B l.length
  let U := origin.joint B W l.length
  let T := U.V.productSum W.V (W.weight.trans U.weight.symm)
  let ha := origin.power_stable B origin_stable hb l.length
  rw [origin.joint_succ] at h
  simp only [value_cons]
  exact finite_append (A:=A) (B:=B) (W:=T) (U:=U.V) (V:=W.V) ha hb
    (Variation.directSum_quotient_right ..).representation
    (Variation.directSum_quotient_left ..).representation (tuple l) h

end
end ZilberPink.Coordinates.RelativeExcess
