import ZilberPink.BKUAnchorAppend
import ZilberPink.BKUAnchorPower

/-!
# Joint arithmetic excess of finite lists of optimal points
-/

namespace ZilberPink.Coordinates.RelativeExcess

open Function Set Filter
open scoped Topology
noncomputable section

open ProjectiveModel OwnEnvelope

open ModelObj WeightedVariation
variable {B : ModelObj} {w : ℤ} (hb : B.M.StableOverAlgebraics) (W : WeightedVariation B.M w)

def tuple : (l : List B.X) → (origin.power B l.length).X
  | [] => Classical.arbitrary origin.X
  | x :: l => ⟨tuple l,x⟩

/-- Use the joint variation on the ordinary power, with its shared
Hodge torus. This need not be the sum of the separate excesses. -/
def value (l : List B.X) : ℤ :=
  excess (B:=origin.power B l.length) (origin.power_stable B origin_stable hb l.length)
    (origin.joint B W l.length).V (tuple l)

theorem value_nil : value hb W [] = 0 := by
  unfold value
  apply excess_of_defined
  exact origin_stable.defined_of_mapsTo isClosed_singleton (fun _ _ _ => Subsingleton.elim (α:=origin.X) _ _)

variable (l : List B.X)

theorem value_cons (x : B.X) :
    let A := origin.power B l.length
    let U := origin.joint B W l.length
    value hb W (x :: l) = excess (B:=A.product B)
      (A.M.stableOverAlgebraics_segre B.M (origin.power_stable B origin_stable hb l.length) hb)
      (U.V.productSum W.V (W.weight.trans U.weight.symm)) ⟨tuple l,x⟩ := by
  change excess (B:=origin.power B (l.length+1)) _ (origin.joint B W (l.length+1)).V _ = _
  rw [origin.joint_succ]
  rfl

theorem value_le_cons {x : B.X} (hx : ZilberPink.point x ∈ optima W.V.data.e univ) :
    value hb W l ≤ value hb W (x :: l) := by
  let A := origin.power B l.length
  let U := origin.joint B W l.length
  let T := U.V.productSum W.V (W.weight.trans U.weight.symm)
  rw [value_cons]
  exact append_lower (A:=A) (B:=B) (W:=T) (origin.power_stable B origin_stable hb l.length) hb
    (Variation.directSum_quotient_right ..).representation
    (Variation.directSum_quotient_left ..).representation (tuple l) hx

theorem finite_no_increase (h : RationalSweep.ArithmeticTest) :
    {x : B.X | ZilberPink.point x ∈ optima W.V.data.e univ ∧ value hb W (x :: l) ≤ value hb W l}.Finite := by
  let A := origin.power B l.length
  let U := origin.joint B W l.length
  let T := U.V.productSum W.V (W.weight.trans U.weight.symm)
  let ha := origin.power_stable B origin_stable hb l.length
  simp only [value_cons]
  exact finite_append (A:=A) (B:=B) (W:=T) (U:=U.V) (V:=W.V) ha hb
    (Variation.directSum_quotient_right ..).representation
    (Variation.directSum_quotient_left ..).representation (tuple l)
    (h.competitors (A:=A.product B) (A.M.stableOverAlgebraics_segre B.M ha hb) T)

end
end ZilberPink.Coordinates.RelativeExcess
