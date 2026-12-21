import ZilberPink.BKUConstantGainArity
import ZilberPink.BKUConstantGainPower
import ZilberPink.ABHClosed

/-!
# Constant orbit dimension and the arity of the arithmetic test

A nonarithmetic tuple has positive envelope dimension. Subtracting
this dimension makes the excess strictly less than the constant
orbit bound when that bound is positive.
-/

namespace ZilberPink.Coordinates.ConstantGain

open ModelObj WeightedVariation Set
noncomputable section

variable {B : ModelObj} {w u : ℤ} (hb : B.M.StableOverAlgebraics) (V C : WeightedVariation B.M w)
    {W : WeightedVariation B.M u} (hc : C.V.data.p (whole B.X) = 0)
    (h : (V.plus C).V.LocalHodgeRepresentation W.V) (hs : PairDrop.SquareSpecials V)

include hc h hs in
theorem gain_le_constant (Y : Subvariety B.X) :
    W.V.envelopeGain hb Y ≤ C.V.data.a (whole B.X) := by
  rw [← OwnEnvelope.power_eq hb W Y 1 (by decide)]
  exact joint_gain_le_constant V C hc h origin 1 hb origin_stable hs _

include hc h hs in
theorem tuple_gain_le (l : List B.X) : RelativeExcess.gain hb W l ≤ C.V.data.a (whole B.X) :=
  joint_gain_le_constant V C hc h origin l.length hb origin_stable hs _

include hc h hs in
/-- All tuples qualify, including repeated and nonoptimal entries. -/
theorem value_lt {n : ℕ} (hn : 0 < n) (ha : C.V.data.a (whole B.X) ≤ n) (l : List B.X) :
    RelativeExcess.value hb W l < (n:ℤ) := by
  let A := origin.power B l.length
  let hA := origin.power_stable B origin_stable hb l.length
  let Y := ZilberPink.point (RelativeExcess.tuple l)
  by_cases he : hA.envelope Y = Y
  · have h₀ : RelativeExcess.value hb W l = 0 :=
      OwnEnvelope.excess_of_defined (B:=A) hA _ ((hA.envelope_eq_iff Y).mp he)
    omega
  have hd := sdim_strictMono A.smooth.1 (lt_of_le_of_ne (hA.le_envelope Y) (Ne.symm he))
  change sdim Y < RelativeExcess.dimension hb l at hd
  have h₀ : 0 ≤ sdim Y := Int.natCast_nonneg _
  have ht := tuple_gain_le hb V C hc h hs l
  rw [RelativeExcess.value_eq]
  omega

include hc h hs in
theorem oneArity : RelativeExcess.OneArity hb W :=
  ⟨max 1 (C.V.data.a (whole B.X)).toNat,by omega,fun l _ _ => value_lt hb V C hc h hs (by omega) (by omega) l⟩

include hb hc h hs in
/-- The arithmetic competitors are tested on one power of the
represented variation, at any positive arity at least the constant
orbit dimension. -/
theorem finite_points {n : ℕ} (hn : 0 < n) (ha : C.V.data.a (whole B.X) ≤ n)
    (hf : CMSweep.ArithmeticCompetitors (S:=origin.power B n) (origin.joint B W n).V) :
    (RelativeExcess.points W).Finite :=
  RelativeExcess.finite_of_one_power hb W hf (fun l _ _ => value_lt hb V C hc h hs hn ha l)

include hb in
theorem optima_of_gain_le_one {r : ℕ} (T : Variation B.M r)
    (hg : ∀ Y, T.envelopeGain hb Y ≤ 1) {A : Set B.X} (ha : Chow.DefinedOverAlgebraics B.M.chow A) :
    optima T.data.e (inside A) = optima T.data.e (B.M.arithmeticInside A) := by
  apply T.optima_eq_arithmetic_of_dominates
  intro Y hy
  refine ⟨hb.envelope Y,⟨B.M.arithmeticClosure_minimal ha hy,hb.envelope_defined Y⟩,hb.le_envelope Y,?_⟩
  by_cases he : hb.envelope Y = Y
  · rw [he]
  have ht := hg Y
  have hd := sdim_strictMono B.smooth.1 (lt_of_le_of_ne (hb.le_envelope Y) (Ne.symm he))
  unfold Variation.envelopeGain at ht
  rw [Variation.source_defect_sdim,Variation.source_defect_sdim]
  omega

include hb hc h hs in
theorem joint_optima_eq_arithmetic (h₁ : C.V.data.a (whole B.X) ≤ 1)
    (D : ModelObj) (hd : D.M.StableOverAlgebraics) (n : ℕ) {A : Set (D.power B n).X}
    (ha : Chow.DefinedOverAlgebraics (D.power B n).M.chow A) :
    optima (D.joint B W n).V.data.e (inside A) =
      optima (D.joint B W n).V.data.e ((D.power B n).M.arithmeticInside A) :=
  optima_of_gain_le_one (B:=D.power B n) (D.power_stable B hd hb n) (D.joint B W n).V
    (fun Y => (joint_gain_le_constant V C hc h D n hb hd hs Y).trans h₁) ha

end
end ZilberPink.Coordinates.ConstantGain
