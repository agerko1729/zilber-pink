import ZilberPink.CMSweepPoints
import ZilberPink.CMSweepTransfer
import ZilberPink.RationalPointReduction
import ZilberPink.RationalPowerReduction

/-!
# Separating an arithmetic point test from a moving rank comparison

The arithmetic test needs only points and inputs defined over the
algebraic numbers. The other test concerns isolated transcendental
point drops, only in moving systems with full monodromy Lie algebra
and only on inputs with maximal period rank.
-/

namespace ZilberPink.Coordinates.CMSweep

open Set AffinePrincipal AffinePrincipal.Incidence
noncomputable section
variable {d r : ℕ} {q : RatPol d} {hq : q ≠ 0}

theorem ArithmeticPointBound.all_weights (h : ArithmeticPointBound)
    (V : Variation (openObj q hq).M r) (Y : Subvariety (openObj q hq).X)
    (ha : Chow.DefinedOverAlgebraics (openObj q hq).M.chow (Y : Set _)) : V.BoundsArithmeticDrops Y := by
  have ht := h.drops V.weightOneRealization Y ha
  simpa only [Variation.BoundsArithmeticDrops,V.weightOneRealization_defect] using ht

theorem ArithmeticPointBound.finite_of_specials (h : ArithmeticPointBound)
    {V : Variation (openObj q hq).M r} (ha : V.ArithmeticSpecials) : V.FiniteOptima :=
  (ha.finiteOptima_iff_arithmetic_drops (stable_open q hq)).mpr (h.all_weights V)

def MovingComparison (P : ∀ {S : ModelObj} {r : ℕ}, S.M.StableOverAlgebraics → Variation S.M r → Prop) : Prop :=
  ∀ (d : ℕ) (q : RatPol d) (hq : q ≠ 0),
    let S := openObj q hq
    ∀ (W : WeightedVariation S.M 0) (z : S.X), W.V.FullMonodromyLie S.smooth z →
      (∀ x, W.V.monodromyDimension x = W.r) → W.V.NoMonodromyInvariants z →
      4 ≤ W.r → 2 ≤ W.V.data.a (whole S.X) → 0 < d → 0 < W.V.data.p (whole S.X) →
      P (stable_open q hq) W.V

theorem arithmetic_of_points (h : RationalPointTest) : ArithmeticPointBound :=
  fun _ q hq V Y _ => (Variation.boundsDrops_of_finite (h.finiteOptima q hq V.V _ Y.isClosed)).arithmeticPoints

theorem loss_of_points (h : RationalPointTest) : MovingComparison GenericLoss :=
  fun _ q hq W _ _ _ _ _ _ _ _ => loss_of_finite _ _ (h.finiteOptima q hq W.V)

theorem moving_transfer (h : MovingComparison GenericLoss) : MovingComparison GenericTransfer :=
  fun d q hq W z hf hr hn h₁ h₂ h₃ h₄ => generic_transfer _ _ (h d q hq W z hf hr hn h₁ h₂ h₃ h₄)

theorem points_of_transfer (ha : ArithmeticPointBound) (ht : MovingComparison GenericTransfer) :
    RationalPointTest := by
  apply RationalWholeTest.pointTest
  apply rationalWholeTest_iff_moving.mpr
  intro d q hq S W z hf hr hn h₁ h₂ h₃ h₄
  have h : W.V.FiniteOptima := finite_of_transfer (stable_open q hq) W.V
    (ht d q hq W z hf hr hn h₁ h₂ h₃ h₄) (ha.all_weights W.V)
  exact fun A hA => h A (S.M.isClosed_of_described (Chow.described_of_definedOverAlgebraics
    (S.M.coordinates_pos z) hA))

theorem rationalPointTest_iff_transfer :
    RationalPointTest ↔ ArithmeticPointBound ∧ MovingComparison GenericTransfer :=
  ⟨fun h => ⟨arithmetic_of_points h,moving_transfer (loss_of_points h)⟩,fun h => points_of_transfer h.1 h.2⟩

theorem rationalPointTest_iff_loss :
    RationalPointTest ↔ ArithmeticPointBound ∧ MovingComparison GenericLoss :=
  ⟨fun h => ⟨arithmetic_of_points h,loss_of_points h⟩,fun h => points_of_transfer h.1 (moving_transfer h.2)⟩

end
end ZilberPink.Coordinates.CMSweep
