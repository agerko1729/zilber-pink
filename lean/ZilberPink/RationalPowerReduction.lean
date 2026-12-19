import ZilberPink.RationalPowerTest
import ZilberPink.AffinePowerJoint

/-!
# Equivalence of the whole-base and moving arithmetic tests

A power of a rational affine complement again has a rational
affine presentation. Applying the restricted test to powers
of the moving adjoint suffices even when the original variation
has a fixed part.
-/

namespace ZilberPink.Coordinates

open ModelObj AffinePrincipal Set
noncomputable section

theorem RationalMovingTest.ordinaryPowerFinite (h : RationalMovingTest)
    {d : ℕ} (q : RationalPolynomial d) (hq : q ≠ 0)
    (W : WeightedVariation (obj (rationalMap d q) (rationalMap_ne hq)).M 0)
    {z : (obj (rationalMap d q) (rationalMap_ne hq)).X}
    (hFull : W.V.FullMonodromyLie (obj (rationalMap d q) (rationalMap_ne hq)).smooth z)
    (hRank : ∀ x, W.V.monodromyDimension x = W.r) (hn : W.V.NoMonodromyInvariants z) :
    (obj (rationalMap d q) (rationalMap_ne hq)).OrdinaryPowerFinite W := by
  let p := rationalMap d q
  have hp : p ≠ 0 := rationalMap_ne hq
  let B := obj p hp
  have hB : B.M.StableOverAlgebraics := stable p (rationalMap_algebraic q) hp
  intro k
  let A := origin.power B k
  let C := obj (powerPolynomial p k) (powerPolynomial_ne_zero p hp k)
  let F : RegularIso A C := powerIso p hp k
  have hA : A.M.StableOverAlgebraics := origin.power_stable B origin_stable hB k
  have hC : C.M.StableOverAlgebraics := stable _ (algebraic_rationalPower q k) _
  let P := origin.joint B W k
  let U := WeightedVariation.pullback F.inverse P
  apply F.arithmeticOptimaFinite hA hC (powerIso_act p hp hB k hC)
  obtain ⟨x,hx⟩ := origin.joint_noMonodromyInvariants B W hn k
  let y := F.map x
  refine h.finite (rationalPower_ne_zero q hq k) (map_rationalPower q k) U y ?_ ?_ ?_
  · exact (P.V.pullback_fullMonodromyLie_iff F.inverse A.smooth C.smooth F.map.symm.surjective
      F.symm.covering F.symm.finite y).mpr (origin.joint_fullMonodromyLie B W hFull k _)
  · intro v
    change (P.V.pullback F.inverse).monodromyDimension v = P.r
    rw [Variation.monodromyDimension,P.V.pullback_monodromy_lie F.inverse F.symm.covering F.symm.finite]
    exact origin.joint_monodromyDimension_eq_rank B W hRank k _
  change (P.V.pullback F.inverse).NoMonodromyInvariants (F.map x)
  rw [Variation.NoMonodromyInvariants,P.V.pullback_monodromy_lie F.inverse F.symm.covering F.symm.finite,
    F.map.symm_apply_apply]
  exact hx

theorem rationalWholeTest_iff_moving : RationalWholeTest ↔ RationalMovingTest := by
  constructor
  · exact fun h d q hq W z _ _ _ _ _ _ _ =>
      h.arithmetic _ (stable (rationalMap d q) (rationalMap_algebraic q) (rationalMap_ne hq)) W
  intro h d q hq W
  let B := obj (rationalMap d q) (rationalMap_ne hq)
  have hB : B.M.StableOverAlgebraics := stable _ (rationalMap_algebraic q) _
  obtain ⟨D⟩ := W.V.exists_monodromySplit_smooth B.smooth (Classical.arbitrary B.X)
  have hp := (B.ordinaryPowerFinite_iff_moving hB W D).mpr
    (h.ordinaryPowerFinite q hq D.moving.weighted D.fullLie D.moving_rank_at D.noMonodromyInvariants)
  have ht := (ArithmeticPullbacks.id hB W).finiteOptima hB ((B.arithmeticJointFinite_iff_powers W hB).mpr hp)
  exact ht _ isClosed_univ

/-- Equivalence with finiteness for arbitrary weights and complex closed inputs
on all smooth stable models. Both sides are freestanding propositions. -/
theorem rationalMovingTest_iff_stable : RationalMovingTest ↔ ∀ B : ModelObj, B.M.StableOverAlgebraics →
    ∀ (r : ℕ) (V : Variation B.M r), V.FiniteOptima :=
  rationalWholeTest_iff_moving.symm.trans rationalWholeTest_iff_stable

end
end ZilberPink.Coordinates
