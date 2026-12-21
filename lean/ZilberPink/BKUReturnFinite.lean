import ZilberPink.BKUReturnSeparated
import ZilberPink.PairDropFiniteness
import ZilberPink.FrozenOneSquare

/-!
# Finiteness on powers with arbitrary frozen factors

As in EllipticFieldPowers, the frozen factors are removed before
using arithmeticity of special subvarieties. Even when arbitrary
period-zero summands occur, it suffices to test arithmetic
competitors on the ordinary powers of the given variation.
-/

namespace ZilberPink.Coordinates.RankOneProducts

open Set ModelObj WeightedVariation CMSweep
noncomputable section
variable {B : ModelObj} {hb : B.M.StableOverAlgebraics} {w : ℤ} {W : WeightedVariation B.M w}

theorem Separated.powers_iff (h : Separated hb W) : B.ArithmeticJointFinite W ↔ PairDrop.ArithmeticPowers W := by
  constructor
  · intro hi n
    have hh := hi.joint hb origin_stable n
    apply (arithmeticCompetitors_iff (origin.power_stable B origin_stable hb n) _).mpr
    exact fun Y _ => (Variation.boundsDrops_of_finite (hh _ Y.isClosed)).arithmetic
  intro hf
  obtain ⟨L,C,hu,hc,hw,hv⟩ := h
  let U := sum L
  have hi : B.ArithmeticJointFinite U := by
    apply (B.arithmeticJointFinite_iff_powers U hb).mpr
    apply (B.ordinaryPowerFinite_iff_complex U hb).mpr
    intro n
    have hs : (origin.power B n).M.StableOverAlgebraics := origin.power_stable B origin_stable hb n
    have hk : (origin.joint B W n).V.LocalHodgeRepresentation (origin.joint B U n).V := by
      have he := representation_ofFn hw (origin.slot_regular B n)
      rw [List.ofFn_eq_map,List.ofFn_eq_map] at he
      exact he
    exact ((origin_powers hb L hu origin origin_stable n).finiteOptima_iff_arithmetic_drops hs).mpr
      ((arithmeticCompetitors_iff hs _).mp ((hf n).representation hk))
  exact B.arithmeticJointFinite_of_representation hb _ _ hv (B.arithmeticJointFinite_plus_fixed hb U C hc hi)

theorem Separated.finiteOptima_of_square (h : Separated hb W)
    (hf : CMSweep.ArithmeticCompetitors (S:=B.product B) (W.V.productSum W.V rfl)) : W.V.FiniteOptima := by
  obtain ⟨L,C,hu,hc,hw,hv⟩ := h
  let U := sum L
  let a := B.M.regular_fst B.M
  let b := B.M.regular_snd B.M
  have hs : (W.V.productSum W.V rfl).LocalHodgeRepresentation (U.V.productSum U.V rfl) :=
    representation_plus (U:=pullback b W) (W:=pullback a W) (U':=pullback b U) (W':=pullback a U)
      (hw.pullback b) (hw.pullback a)
  have hA : (B.product B).M.StableOverAlgebraics := B.M.stableOverAlgebraics_segre B.M hb hb
  have hU : (U.V.productSum U.V rfl).FiniteOptima :=
    ((origin_square hb L hu).finiteOptima_iff_arithmetic_drops hA).mpr
      ((CMSweep.arithmeticCompetitors_iff hA _).mp (hf.representation hs))
  exact hv.finiteOptima B.smooth (FrozenOne.fixed_of_square U U C B.M.regular_id hU (.refl _) hc)

theorem small_powers_iff (hb : B.M.StableOverAlgebraics) (L : List (WeightedVariation B.M w))
    (hL : ∀ T ∈ L, T.V.data.a (whole B.X) ≤ 1 ∨ T.V.data.p (whole B.X) = 0) :
    B.ArithmeticJointFinite (sum L) ↔ PairDrop.ArithmeticPowers (sum L) :=
  (Separated.of_small hb L hL).powers_iff

end
end ZilberPink.Coordinates.RankOneProducts
