import ZilberPink.BKUArithmeticRoute
import ZilberPink.ABZMoving
import ZilberPink.BKUPowerObstruction

/-!
# Separating stable power finiteness from the passage to complex parameters
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open AffinePrincipal ModelObj

/-- Stable power finiteness is exactly the rational point problem.
No comparison of an arbitrary fixed filtration enters either direction. -/
theorem stablePowerFiniteness_iff_rational : StablePowerFiniteness ↔ RationalPointTest := by
  rw [← rationalWholeTest_iff_points]
  constructor
  · intro h d q hq W
    let B := obj (rationalMap d q) (rationalMap_ne hq)
    have hb : B.M.StableOverAlgebraics := stable _ (rationalMap_algebraic q) _
    have hj := (B.arithmeticJointFinite_iff_powers W hb).mpr (h B W hb)
    exact (ArithmeticPullbacks.id hb W).finiteOptima hb hj _ isClosed_univ
  · intro h B W hb
    exact (B.arithmeticJointFinite_iff_powers W hb).mp (h.joint B hb W)

/-- Measurements on one moving adjoint per system suffice for the
old separation of the arithmetic and realization problems. -/
theorem stablePowerFiniteness_of_moving
    (h : ∀ (B : ModelObj) (W : WeightedVariation B.M 0), B.M.StableOverAlgebraics →
      ∃ (z : B.X) (D : W.V.MonodromySplit B.smooth z), B.ComparedPowers D.moving.weighted) :
    StablePowerFiniteness := by
  intro B W hb
  obtain ⟨z,D,hD⟩ := h B W hb
  exact (B.ordinaryPowerFinite_iff_moving hb W D).mpr (fun i A hA => (hD.measured.descend hb i A hA).1)

namespace BKU

theorem Conjecture.powers (h : Conjecture) : StablePowerFiniteness :=
  stablePowerFiniteness_iff_rational.mpr (conjecture_iff_analytic.mp h).rationalWholeTest.pointTest

theorem iff_rational_of_realizations (h : RemainingRealizations) : Conjecture ↔ RationalPointTest :=
  ⟨fun hp => stablePowerFiniteness_iff_rational.mp hp.powers,
    fun hp => of_comparisons h (stablePowerFiniteness_iff_rational.mpr hp)⟩

/-- A simultaneous existence and finiteness assertion on selected
systems costs precisely the separate realization premise and the target. -/
theorem selected_powers_iff : CurveAndHigherPowers ↔ RemainingRealizations ∧ Conjecture := by
  constructor
  · intro h
    refine ⟨?_,conjecture_iff_analytic.mpr ?_⟩
    · intro B r V hs hd hr ha hm _
      obtain ⟨R,_⟩ := h B r V hs hd hr ha hm
      exact ⟨R⟩
    rw [analyticZilberPink_iff_integral,integralZilberPink_iff_stalk,stalkZilberPink_iff,zilberPink_iff_atypicalLocus]
    exact (h.arithmeticFiniteness (noncompactGeometry_iff_higher.mp noncompactGeometry)).atypicalLocus
  · rintro ⟨h,hp⟩
    exact h.compare hp.powers

theorem of_selected_comparisons (h : CurveAndHigherComparisons) : Conjecture :=
  (selected_powers_iff.mp h.powers).2

theorem of_realizations_and_rational_comparisons (h : RemainingRealizations)
    (e : RationalComparisons) : Conjecture :=
  (iff_rational_of_realizations h).mpr (rationalPointTest_of_short_detectors e)

end BKU

end
end ZilberPink.Coordinates
