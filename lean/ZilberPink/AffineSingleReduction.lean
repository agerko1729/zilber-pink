import ZilberPink.AffinePowerPoint
import ZilberPink.AffineMovingPowers
import ZilberPink.PointUnfreeze

/-!
# The single moving system and point tests on affine complements
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

theorem AffineSingleBound.powers (h : AffineSingleBound) : AffineMovingPowers := by
  intro d p hp B W z hF _ hm _ he _ n
  exact AffinePrincipal.ordinaryPower_openOrbitBound h p hp W hF hm he n

/-- No frozen parameters or products appear in the test. Its
universality in the ambient dimension and rank is essential. -/
theorem analyticZilberPink_iff_single : AnalyticZilberPink ↔ AffineSingleBound := by
  refine ⟨fun h d p hp W _ _ _ _ _ _ _ => ?_,fun h => analyticZilberPink_iff_affine_powers.mpr h.powers⟩
  let B := AffinePrincipal.obj p hp
  have hZ := zilberPink_iff_moving_generic_bound.mpr (analyticZilberPink_iff_moving.mp h)
  exact Variation.openOrbitBound_of_numerical_nondense B.smooth
    (zilberPink_iff_numerical_nondensity.mp hZ B _ W.V)

/-- For point drops too, one power of the moving system suffices
to handle the fixed summand of the original variation. -/
theorem AffineSinglePointBound.bound (h : AffineSinglePointBound) {d r : ℕ} {p : PrimeChart.Pol d}
    {hp : p ≠ 0} (V : Variation (AffinePrincipal.obj p hp).M r)
    (he : V.data.p (whole (AffinePrincipal.obj p hp).X) = sdim (whole (AffinePrincipal.obj p hp).X)) :
    V.OpenPointBound := by
  let B := AffinePrincipal.obj p hp
  obtain ⟨z⟩ := (inferInstance : Nonempty B.X)
  obtain ⟨D⟩ := V.exists_monodromySplit_smooth B.smooth z
  let W := D.moving.weighted
  let C := D.fixed.weighted
  let n := (C.V.pointOrbitRank z).toNat + 1
  have hn : C.V.pointOrbitRank z < n := by unfold n; omega
  have ht : W.V.data.p (whole B.X) = d :=
    ((congrFun D.moving_period _).trans he).trans (AffinePrincipal.dimension p hp)
  have hh := AffinePrincipal.ordinaryPower_openPointBound h p hp W D.fullLie D.moving_rank_at ht n
  have hj : D.joint.V.OpenPointBound := W.openPointBound_fixed_of_power C z D.zero hn hh
  exact hj.orbit D.orbit
end
end ZilberPink.Coordinates
