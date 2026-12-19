import ZilberPink.AffineSingleReduction
import ZilberPink.PointSliceAffine

/-!
# The integral conjecture is equivalent to non-density of point drops on affine complements
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace AffineSinglePointBound

variable (h : AffineSinglePointBound)
include h

/-- The inductive hypothesis applies to arbitrary weights on a smooth
piece of the slice. That piece is projected afresh to a principal open. -/
theorem orbit_lt (n : ℕ) (B : ModelObj) {r : ℕ} (V : Variation B.M r)
    (hd : sdim (whole B.X) < n) (he : V.data.p (whole B.X) = sdim (whole B.X)) :
    V.OpenOrbitBound := by
  induction n generalizing B r with
  | zero =>
    have ht : 0 ≤ sdim (whole B.X) := Int.natCast_nonneg _
    omega
  | succ n ih =>
    obtain ⟨d,⟨G⟩⟩ := B.M.exists_coverProjection
    have hu : sdim (whole G.targetModel.X) = sdim (whole B.X) :=
      G.project_dimension.trans G.source_dimension
    apply G.bound_of_target V he
    intro k W _ hp
    refine W.openOrbitBound_of_point_slices (AffinePrincipal.sliceCoord G.p G.ne_zero)
      (AffinePrincipal.sliceCoord_regular _ _) (AffinePrincipal.sliceCoord_separates _ _) hp (h.bound W hp) ?_
    intro C hl hc
    obtain ⟨P⟩ := G.targetModel.exists_smoothPiece C
    have ht : P.regular.imageClosure (whole P.B.X) = C := by
      apply SetLike.coe_injective
      change closure (P.val '' univ) = _
      rw [image_univ,P.closure_range]
    have hm : sdim (whole P.B.X) = sdim C := by
      rw [← P.regular.sdim_imageClosure_eq_of_injOn _ P.embedding.injective.injOn,ht]
    have hw : (W.pullback P.regular).data.p (whole P.B.X) = sdim (whole P.B.X) := by
      rw [W.pullback_period P.regular G.targetModel.smooth,ht,hm,hc]
    have hh := ih P.B (W.pullback P.regular) (by omega) hw
    exact P.source_drops_of_nondense W (hh.nondense hw)

theorem immersive : ImmersiveNonDensity := by
  intro B r V _ _ he _ _ _
  exact (h.orbit_lt ((sdim (whole B.X)).toNat + 1) B V (by omega) he).nondense he

end AffineSinglePointBound

/-- Both sides are open. The point test is universal in dimension and
rank and allows arbitrary complex coefficients for the complement. -/
theorem analyticZilberPink_iff_points : AnalyticZilberPink ↔ AffineSinglePointBound :=
  ⟨fun h => (analyticZilberPink_iff_single.mp h).points,fun h =>
    analyticZilberPink_iff_moving.mpr (zilberPink_iff_moving_generic_bound.mp
      (zilberPink_iff_immersive_nondensity.mpr h.immersive))⟩
end
end ZilberPink.Coordinates
