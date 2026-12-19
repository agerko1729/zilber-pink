import ZilberPink.ProductUnfreeze
import ZilberPink.AffineZilberPink
import ZilberPink.TRArithmetic

/-!
# Eliminating frozen fibers by testing ordinary powers of the moving system
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

/-- These are ordinary independent copies on a product base. There
are no constant Hodge structures in the list of factors. -/
def AffineMovingPowers : Prop :=
  ∀ (d : ℕ) (p : PrimeChart.Pol d) (hp : p ≠ 0),
    let B := AffinePrincipal.obj p hp
    ∀ (W : WeightedVariation B.M 0) (z : B.X), W.V.FullMonodromyLie B.smooth z →
      4 ≤ W.r → (∀ x, W.V.monodromyDimension x = W.r) →
      0 < d → W.V.data.p (whole B.X) = d → (d : ℤ) < W.V.data.a (whole B.X) →
      ∀ n : ℕ, (ModelObj.origin.joint B W n).V.OpenOrbitBound

theorem AffineMovingPowers.frozen (h : AffineMovingPowers) : AffineMovingBound := by
  intro d p hp B W z hF hr hm hd he ha L
  let C := W.frozenList L
  let n := (C.V.pointOrbitRank z).toNat + 1
  have hn : C.V.pointOrbitRank z < n := by unfold n; omega
  exact W.openOrbitBound_fixed_of_power C z (W.frozenList_period_zero L _) hn (h d p hp W z hF hr hm hd he ha n)

theorem analyticZilberPink_iff_affine_powers : AnalyticZilberPink ↔ AffineMovingPowers := by
  refine ⟨fun h d p hp W _ _ _ _ _ _ _ n => ?_,fun h => analyticZilberPink_iff_affine.mpr h.frozen⟩
  let B := AffinePrincipal.obj p hp
  have hZ := zilberPink_iff_moving_generic_bound.mpr (analyticZilberPink_iff_moving.mp h)
  exact Variation.openOrbitBound_of_numerical_nondense (ModelObj.origin.power B n).smooth
    (zilberPink_iff_numerical_nondensity.mp hZ _ _ (ModelObj.origin.joint B W n).V)
end
end ZilberPink.Coordinates
