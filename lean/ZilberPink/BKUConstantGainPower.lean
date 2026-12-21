import ZilberPink.BKUAnchorGain
import ZilberPink.PairDropPowers
import ZilberPink.FFPeriodZero
import ZilberPink.EALow

/-!
# A uniform orbit allowance for a constant summand

Pullbacks of a period-zero variation are all represented by one
frozen fiber. Consequently, adjoining such a variation costs at
most its generic orbit dimension on an external power, independently
of the exponent and the irreducible input.
-/

namespace ZilberPink.Coordinates.ConstantGain

open ModelObj WeightedVariation
noncomputable section

variable {B : ModelObj} {w u : ℤ} (V C : WeightedVariation B.M w)
    {W : WeightedVariation B.M u} (hc : C.V.data.p (whole B.X) = 0)
    (h : (V.plus C).V.LocalHodgeRepresentation W.V) (D : ModelObj) (n : ℕ)

include hc h in
theorem joint_representation (z : B.X) :
    ((D.joint B V n).plus (pullback ((D.power B n).M.regular_const B.M z) C)).V.LocalHodgeRepresentation
      (D.joint B W n).V := by
  let K := pullback ((D.power B n).M.regular_const B.M z) C
  apply representation_sum (D.slotList B W n)
  intro U hU
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hU
  let f := D.slot_regular B n i
  have hv : (D.joint B V n).V.LocalHodgeRepresentation (pullback f V).V :=
    (quotient_of_mem (show pullback f V ∈ D.slotList B V n from List.mem_map.mpr ⟨i,hi,rfl⟩)).representation
  have hk : K.V.LocalHodgeRepresentation (pullback f C).V :=
    (C.freeze_quotient_of_period_zero B.smooth hc z).representation.pullback f
  exact (representation_plus hv hk).trans (h.pullback f)

include hc h in
/-- The comparison holds for every nested pair in the power. -/
theorem joint_increment_le {Y Z : Subvariety (D.power B n).X} (hle : Z ≤ Y) :
    (D.joint B W n).V.data.a Y - (D.joint B W n).V.data.a Z ≤
      (D.joint B V n).V.data.a Y - (D.joint B V n).V.data.a Z + C.V.data.a (whole B.X) := by
  let A := D.power B n
  let z := Classical.arbitrary B.X
  let T := D.joint B V n
  let K := pullback (A.M.regular_const B.M z) C
  have hi := (joint_representation V C hc h D n z).increment A.smooth hle
  have hu : (T.plus K).V.data.a Y ≤ T.V.data.a Y + K.V.data.a Y :=
    T.V.directSum_domain_le K.V (T.weight.trans K.weight.symm) Y
  have hl : T.V.data.a Z ≤ (T.plus K).V.data.a Z := (MovingField.left T K).orbit_le Z
  have hh : K.V.data.a Y ≤ C.V.data.a (whole B.X) :=
    (C.V.pullback_ranks (A.M.regular_const B.M z) B.smooth Y).2.le.trans (C.V.domain_mono (le_whole _))
  change (T.plus K).V.data.a Z - (D.joint B W n).V.data.a Z ≤
    (T.plus K).V.data.a Y - (D.joint B W n).V.data.a Y at hi
  change _ ≤ T.V.data.a Y - T.V.data.a Z + _
  omega

variable (hb : B.M.StableOverAlgebraics) (hd : D.M.StableOverAlgebraics)

include hc h in
theorem joint_gain_le (Y : Subvariety (D.power B n).X) :
    (D.joint B W n).V.envelopeGain (B:=D.power B n) (D.power_stable B hd hb n) Y ≤
      (D.joint B V n).V.envelopeGain (B:=D.power B n) (D.power_stable B hd hb n) Y +
        C.V.data.a (whole B.X) :=
  joint_increment_le V C hc h D n ((D.power_stable B hd hb n).le_envelope Y)

include hc h in
theorem joint_gain_le_constant (hs : PairDrop.SquareSpecials V) (Y : Subvariety (D.power B n).X) :
    (D.joint B W n).V.envelopeGain (B:=D.power B n) (D.power_stable B hd hb n) Y ≤
      C.V.data.a (whole B.X) := by
  have hi := joint_gain_le V C hc h D n hb hd Y
  have he := (PairDrop.power_arithmetic V hb hs D hd n).domain_envelope (D.power_stable B hd hb n) Y
  unfold Variation.envelopeGain at hi ⊢
  rwa [he,sub_self,zero_add] at hi

end
end ZilberPink.Coordinates.ConstantGain
