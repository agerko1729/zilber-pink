import ZilberPink.ABZRealization

/-!
# Arithmetic tests on ordinary powers of the moving summand

A single choice of realization and moving summand suffices
for each input system. No estimates on a fixed Hodge
structure or on products with auxiliary bases are needed.
-/

namespace ZilberPink.Coordinates

open ModelObj

variable {P : ModelObj → Prop}

def OrdinaryPowersClosed (P : ModelObj → Prop) : Prop :=
  ∀ B : ModelObj, P B → B.M.StableOverAlgebraics → ∀ i : ℕ, P (origin.power B i)

theorem fullLieArithmeticOn_iff_finiteOptima_of_powers (hc : OrdinaryPowersClosed P) :
    FullLieArithmeticOn P ↔ ∀ B : ModelObj, P B → B.M.StableOverAlgebraics →
      ∀ (r : ℕ) (V : Variation B.M r), V.FiniteOptima := by
  refine ⟨fun h B hp hB _ V => ?_,fun h B hp hB W z _ _ _ A hA => ?_⟩
  · obtain ⟨S⟩ := V.exists_monodromySplit_smooth B.smooth (Classical.arbitrary B.X)
    apply (ArithmeticPullbacks.id hB V.asWeighted).finiteOptima hB
    apply (B.arithmeticJointFinite_iff_moving hB V.asWeighted S).mpr
    apply (B.arithmeticJointFinite_iff_powers S.moving.weighted hB).mpr
    intro i A ha
    let x := Classical.arbitrary (origin.power B i).X
    exact h.finite (origin.power B i) (hc B hp hB i) (origin.power_stable B origin_stable hB i)
      (origin.joint B S.moving.weighted i) (origin.joint_fullMonodromyLie B S.moving.weighted S.fullLie i x) ha
  exact h B hp hB W.r W.V A
    (B.M.isClosed_of_described (Chow.described_of_definedOverAlgebraics (B.M.coordinates_pos z) hA))

theorem ModelObj.ordinaryPowerFinite_iff_moving (B : ModelObj) (hB : B.M.StableOverAlgebraics)
    {w : ℤ} (V : WeightedVariation B.M w) {z : B.X} (D : V.V.MonodromySplit B.smooth z) :
    B.OrdinaryPowerFinite V ↔ B.OrdinaryPowerFinite D.moving.weighted :=
  (B.arithmeticJointFinite_iff_powers V hB).symm.trans
    ((B.arithmeticJointFinite_iff_moving hB V D).trans (B.arithmeticJointFinite_iff_powers D.moving.weighted hB))

def MeasuredMovingRealizations : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [IrreducibleSpace X] (n : ℕ)
    (M : ProjectiveModel X n) (hs : M.Smooth) (W : WeightedVariation M 0) (z : X),
    W.V.FullMonodromyLie hs z → 4 ≤ W.r → 2 ≤ W.V.data.a (whole X) →
      ∃ (R : W.RepresentedOnCover) (x : R.B.X) (D : R.W.V.MonodromySplit R.B.smooth x),
        R.B.MeasuredPowers D.moving.weighted

/-- Conditional on the existence and estimates in the first
premise and the noncompact geometry in the second. -/
theorem arithmeticFiniteness_of_measuredMoving (hr : MeasuredMovingRealizations) (hg : NoncompactGeometry) :
    ArithmeticFiniteness := by
  apply arithmeticFiniteness_of_powers _ hg
  intro X _ _ n M hs W z hw hk ha
  obtain ⟨R,x,D,h⟩ := hr X n M hs W z hw hk ha
  refine ⟨R,(R.B.ordinaryPowerFinite_iff_moving R.stable R.W D).mpr ?_⟩
  exact fun i A hA => (h.descend R.stable i A hA).1

end ZilberPink.Coordinates
