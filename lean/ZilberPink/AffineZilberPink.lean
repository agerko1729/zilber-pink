import ZilberPink.AffineMovingBound
import ZilberPink.AffinePrincipalImmersion
import ZilberPink.AnalyticZilberPink

/-!
# The integral conjecture is equivalent to a bound on principal opens of affine spaces
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

theorem AffineMovingBound.immersive (h : AffineMovingBound) : ImmersiveNonDensity := by
  intro B r V _ _ he _ _ _
  obtain ⟨d,⟨G⟩⟩ := B.M.exists_coverProjection
  have hb := G.bound_of_target V he (fun _ W _ hw => h.bound W hw)
  exact hb.nondense he

/-- The equivalence uses a direct image along a finite covering, possibly
increasing the rank. It gives no field of definition for the hypersurface. -/
theorem zilberPink_iff_affine : ZilberPinkConjecture ↔ AffineMovingBound := by
  refine ⟨fun h d p hp W _ _ _ _ _ _ _ L => ?_,fun h =>
    zilberPink_iff_immersive_nondensity.mpr h.immersive⟩
  let B := AffinePrincipal.obj p hp
  exact Variation.openOrbitBound_of_numerical_nondense B.smooth
    (zilberPink_iff_numerical_nondensity.mp h B _ (W.withFrozen L).V)

theorem analyticZilberPink_iff_affine : AnalyticZilberPink ↔ AffineMovingBound :=
  analyticZilberPink_iff_moving.trans (zilberPink_iff_moving_generic_bound.symm.trans zilberPink_iff_affine)
end
end ZilberPink.Coordinates
