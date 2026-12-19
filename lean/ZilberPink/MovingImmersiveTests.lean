import ZilberPink.MovingGenericBound
import ZilberPink.PeriodMovingCover

/-!
# Testing arithmetic realizations of maximal period rank and full monodromy Lie algebra
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

/-- Uniform requirements are confined to generically immersive
weight-zero systems with full Lie algebra of monodromy. The test P
is imposed on the *chosen* arithmetic realization. -/
def MovingImmersiveTests (P : ∀ B : ModelObj, WeightedVariation B.M 0 → Prop) : Prop :=
  ∀ (B : ModelObj) (W : WeightedVariation B.M 0) (z : B.X),
    (∀ x, Nonempty (FaithfulSpread B x)) → W.V.FullMonodromyLie B.smooth z →
    4 ≤ W.r → (∀ x, W.V.monodromyDimension x = W.r) →
    0 < W.V.data.p (whole B.X) → W.V.data.p (whole B.X) = sdim (whole B.X) →
    W.V.data.p (whole B.X) < W.V.data.a (whole B.X) →
    ∃ R : W.V.MovingLoopRealization B.smooth, P R.B R.W

theorem MovingImmersiveTests.immersive {P : ∀ B : ModelObj, WeightedVariation B.M 0 → Prop}
    (h : MovingImmersiveTests P) (ha : ArithmeticPowers P) : ImmersiveNonDensity := by
  apply ImmersiveNonDensity.of_moving
  intro B r V z D hf hr hp he hd
  obtain ⟨R,hR⟩ := h B D.moving.weighted z hf D.fullLie hr D.moving_rank_at hp he hd
  exact Variation.openOrbitBound_of_numerical_nondense B.smooth (V.numerical_nondense_of_finiteOptima
    (D.finiteOptima_of_movingRealization R (ha R.B R.W R.stable hR)))

def MovingJetTests : Prop := MovingImmersiveTests (fun B W => B.DropJetPowers W)

theorem ImmersiveJetTests.moving (h : ImmersiveJetTests) : MovingJetTests :=
  fun B W _ hf _ hr hm hp he hd => h B W.r W.V hf hp he hd hr (fun x => (hm x).symm ▸ hr)

/-- Conditional on the realization and the estimates on its powers. -/
theorem zilberPink_of_moving_jets (h : MovingJetTests) : ZilberPinkConjecture :=
  zilberPink_iff_immersive_nondensity.mpr (MovingImmersiveTests.immersive h
    (fun B W hs hj => (B.arithmeticJointFinite_iff_powers W hs).mpr (hj.finite hs)))
end
end ZilberPink.Coordinates
