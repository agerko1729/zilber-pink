import ZilberPink.MovingFieldRank
import ZilberPink.EllipticFieldPowers

/-!
# Fields of definition of moving elliptic systems

Special subvarieties of a full weight-zero representation
are special already for the nonconstant elliptic factors.
This includes the moving summand in the monodromy split.
-/

namespace ZilberPink.Coordinates.EllipticField

open WeightedVariation
noncomputable section
variable {B : ModelObj} {hb : B.M.StableOverAlgebraics} {W : WeightedVariation B.M 1}
    {r : ℕ} {T : Variation B.M r} {z : B.X}

theorem Separated.full_specials (h : Separated hb W) (hq : W.V.LocalHodgeRepresentation T)
    (hw : T.weight = 0) (ht : T.FullMonodromyLie B.smooth z) : T.ArithmeticSpecials := by
  obtain ⟨U,C,hu,hc,_,hr⟩ := h
  exact MovingField.arithmeticSpecials U C hw ht hc (hr.trans hq) hu.arithmeticSpecials

theorem Separated.full_excess (h : Separated hb W) (hq : W.V.LocalHodgeRepresentation T)
    (hw : T.weight = 0) (ht : T.FullMonodromyLie B.smooth z) (x : B.X) :
    OwnEnvelope.excess hb T x = -sdim (hb.envelope (point x)) :=
  OwnEnvelope.excess_of_arithmetic_specials hb T (h.full_specials hq hw ht)

theorem Separated.moving_specials (h : Separated hb W) (hq : W.V.LocalHodgeRepresentation T)
    (D : T.MonodromySplit B.smooth z) : D.moving.variation.ArithmeticSpecials :=
  h.full_specials (hq.trans (T.endSubsystem_representation B.smooth z D.moving)) rfl D.fullLie

open AffinePrincipal Legendre.Factors
variable {d k : ℕ} {p : PrimeChart.Pol d} {hp : p ≠ 0} (ha : PrimeChart.ArithmeticProjection.Algebraic p)
    {V : Fin k → Variation (obj p hp).M 2} (hV : ∀ i, (V i).IsElliptic)
    {U : Variation (obj p hp).M r} (hU : (ellipticSum hV).V.LocalHodgeRepresentation U)
    {u : (obj p hp).X}

include ha hU in
theorem principal_moving_specials (D : U.MonodromySplit (obj p hp).smooth u) : D.moving.variation.ArithmeticSpecials :=
  (Separated.ellipticSum (hb:=stable p ha hp) (principal_lines p hp ha) hV).moving_specials hU D

include hU in
theorem principal_full_excess (hw : U.weight = 0) (ht : U.FullMonodromyLie (obj p hp).smooth u) (x : (obj p hp).X) :
    OwnEnvelope.excess (stable p ha hp) U x = -sdim ((stable p ha hp).envelope (point x)) :=
  (Separated.ellipticSum (hb:=stable p ha hp) (principal_lines p hp ha) hV).full_excess hU hw ht x

end
end ZilberPink.Coordinates.EllipticField
