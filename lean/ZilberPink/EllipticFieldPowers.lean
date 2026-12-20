import ZilberPink.EllipticFieldSeparated
import ZilberPink.AAJFixed

/-!
# Arithmetic competitors for elliptic sums

Over a stable base with enough rational curves, the only
open finiteness test for all ordinary powers uses arithmetic
competitors. A single square suffices for the base.
-/

namespace ZilberPink.Coordinates.EllipticField

open Set ModelObj WeightedVariation CMSweep
noncomputable section
variable {B : ModelObj} {hb : B.M.StableOverAlgebraics} {W : WeightedVariation B.M 1}

def ArithmeticPowers (V : WeightedVariation B.M 1) : Prop :=
  ∀ n, ArithmeticCompetitors (origin.joint B V n).V

theorem Separated.powers_iff (h : Separated hb W) : B.ArithmeticJointFinite W ↔ ArithmeticPowers W := by
  constructor
  · intro hi n
    have hh := hi.joint hb origin_stable n
    apply (arithmeticCompetitors_iff (origin.power_stable B origin_stable hb n) _).mpr
    exact fun Y _ => (Variation.boundsDrops_of_finite (hh _ Y.isClosed)).arithmetic
  intro hf
  obtain ⟨U,C,hu,hc,hw,hv⟩ := h
  have hi : B.ArithmeticJointFinite U := by
    apply (B.arithmeticJointFinite_iff_powers U hb).mpr
    apply (B.ordinaryPowerFinite_iff_complex U hb).mpr
    intro n
    have hs : (origin.power B n).M.StableOverAlgebraics := origin.power_stable B origin_stable hb n
    have hk : (origin.joint B W n).V.LocalHodgeRepresentation (origin.joint B U n).V := by
      have he := representation_ofFn hw (origin.slot_regular B n)
      rw [List.ofFn_eq_map,List.ofFn_eq_map] at he
      exact he
    exact ((hu.power origin origin_stable n).arithmeticSpecials.finiteOptima_iff_arithmetic_drops hs).mpr
      ((arithmeticCompetitors_iff hs _).mp ((hf n).representation hk))
  exact B.arithmeticJointFinite_of_representation hb _ _ hv (B.arithmeticJointFinite_plus_fixed hb U C hc hi)

open AffinePrincipal Legendre.Factors
variable {d k : ℕ} {p : PrimeChart.Pol d} {hp : p ≠ 0} (ha : PrimeChart.ArithmeticProjection.Algebraic p)
    {V : Fin k → Variation (obj p hp).M 2} (hV : ∀ i, (V i).IsElliptic)

include ha in
theorem principal_specials (h : ∀ i, 0 < (V i).data.p (whole (obj p hp).X)) :
    (ellipticSum hV).V.ArithmeticSpecials :=
  (Blocks.ellipticSum (hb:=stable p ha hp) (principal_lines p hp ha) hV h).arithmeticSpecials

include ha in
theorem principal_square
    (h : ArithmeticCompetitors (S:=(obj p hp).product (obj p hp)) ((ellipticSum hV).V.productSum (ellipticSum hV).V rfl)) :
    Variation.PullbackZilberPink (A:=obj p hp) (ellipticSum hV).V :=
  (ellipticSum hV).V.pullbackZilberPink_iff.mpr
    ((Separated.ellipticSum (hb:=stable p ha hp) (principal_lines p hp ha) hV).finiteOptima_of_square h)

include ha in
theorem principal_powers_iff :
    (obj p hp).ArithmeticJointFinite (ellipticSum hV) ↔ ArithmeticPowers (ellipticSum hV) :=
  (Separated.ellipticSum (hb:=stable p ha hp) (principal_lines p hp ha) hV).powers_iff

end
end ZilberPink.Coordinates.EllipticField
