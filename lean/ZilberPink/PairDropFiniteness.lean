import ZilberPink.PairDropPowers
import ZilberPink.AAJFixed
import ZilberPink.RationalSweepWhole
import ZilberPink.FrozenOneArithmetic

/-!
# A square suffices for the fields of definition on all powers

Finiteness still needs bounds for arithmetic competitors
on the individual powers. The universal arithmetic point
test would supply those bounds.
-/

namespace ZilberPink.Coordinates.PairDrop

open ModelObj WeightedVariation CMSweep
noncomputable section
variable {A B : ModelObj} {w : ℤ} (W : WeightedVariation B.M w) (hb : B.M.StableOverAlgebraics)

def ArithmeticPowers : Prop := ∀ n, ArithmeticCompetitors (origin.joint B W n).V

include hb in
theorem powers_iff (h : SquareSpecials W) : B.ArithmeticJointFinite W ↔ ArithmeticPowers W := by
  constructor
  · intro hi n
    have hh := hi.joint hb origin_stable n
    apply (arithmeticCompetitors_iff (origin.power_stable B origin_stable hb n) _).mpr
    exact fun Y _ => (Variation.boundsDrops_of_finite (hh _ Y.isClosed)).arithmetic
  intro hf
  apply (B.arithmeticJointFinite_iff_powers W hb).mpr
  apply (B.ordinaryPowerFinite_iff_complex W hb).mpr
  intro n
  have hs : (origin.power B n).M.StableOverAlgebraics := origin.power_stable B origin_stable hb n
  exact ((power_arithmetic W hb h origin origin_stable n).finiteOptima_iff_arithmetic_drops hs).mpr
    ((arithmeticCompetitors_iff hs _).mp (hf n))

include hb in
theorem joint_of_arithmeticTest (h : SquareSpecials W) (ht : RationalSweep.ArithmeticTest) : B.ArithmeticJointFinite W :=
  (powers_iff W hb h).mpr fun n => ht.competitors (origin.power_stable B origin_stable hb n) _

include hb in
theorem finite_pullbacks (h : SquareSpecials W) (hf : ArithmeticPowers W) (C : WeightedVariation B.M w)
    (hc : C.V.data.p (whole B.X) = 0) {v : ℤ} (T : WeightedVariation B.M v) (hq : (W.plus C).V.LocalHodgeRepresentation T.V)
    (L : List (WeightedVariation A.M v))
    (hL : ∀ U ∈ L, ∃ (f : A.X → B.X) (hr : A.M.RegularInCharts B.M f), pullback hr T = U) :
    (sum L).V.FiniteOptima := by
  have ht := B.arithmeticJointFinite_plus_fixed hb W C hc ((powers_iff W hb h).mpr hf)
  exact A.finiteOptima_of_pullbacks B T L hL hb (B.arithmeticJointFinite_of_representation hb _ _ hq ht)

end
end ZilberPink.Coordinates.PairDrop
