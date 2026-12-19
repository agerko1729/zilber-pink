import ZilberPink.AffinePowerBound
import ZilberPink.PointOrbitBound

/-!
# Testing the point bound on ordinary affine powers
-/

namespace ZilberPink.Coordinates

open Set ModelObj
noncomputable section

/-- The single-system test restricted to points of the base. -/
def AffineSinglePointBound : Prop :=
  ∀ (d : ℕ) (p : PrimeChart.Pol d) (hp : p ≠ 0),
    let B := AffinePrincipal.obj p hp
    ∀ (W : WeightedVariation B.M 0) (z : B.X), W.V.FullMonodromyLie B.smooth z →
      4 ≤ W.r → (∀ x, W.V.monodromyDimension x = W.r) →
      0 < d → W.V.data.p (whole B.X) = d → (d : ℤ) < W.V.data.a (whole B.X) →
      W.V.OpenPointBound

theorem AffineSingleBound.points (h : AffineSingleBound) : AffineSinglePointBound := by
  intro d p hp B W z hFull hr hRank hd hPeriod ha
  exact (h d p hp W z hFull hr hRank hd hPeriod ha).points

theorem ModelObj.RegularIso.openPointBound {A B : ModelObj} (F : RegularIso A B)
    {w : ℤ} {W : WeightedVariation B.M w}
    (h : (WeightedVariation.pullback F.regular W).V.OpenPointBound) : W.V.OpenPointBound := by
  have he : WeightedVariation.pullback F.inverse (WeightedVariation.pullback F.regular W) =
      WeightedVariation.pullback B.M.regular_id W :=
    WeightedVariation.pullback_eq_of_comp F.inverse F.regular B.M.regular_id W
      (funext F.map.apply_symm_apply)
  have hh := h.pullback_finite F.inverse F.map.symm.surjective F.symm.finite
  change (WeightedVariation.pullback F.inverse (WeightedVariation.pullback F.regular W)).V.OpenPointBound at hh
  rw [he] at hh
  exact hh

namespace AffinePrincipal

variable (h : AffineSinglePointBound) {d : ℕ} (p : PrimeChart.Pol d) (hp : p ≠ 0)
include h

theorem openPointBound_of_iso {B : ModelObj} (F : RegularIso (obj p hp) B)
    (W : WeightedVariation B.M 0) {z : B.X} (hFull : W.V.FullMonodromyLie B.smooth z)
    (hRank : ∀ x, W.V.monodromyDimension x = W.r) (hPeriod : W.V.data.p (whole B.X) = sdim (whole B.X)) :
    W.V.OpenPointBound := by
  apply F.openPointBound
  rcases range_of_iso p hp F W hFull hRank hPeriod with hu | ⟨y,hm,hr,hg,hd,he,ha⟩
  · exact hu.points
  exact h d p hp _ y hm hr hg hd he ha

theorem ordinaryPower_openPointBound (W : WeightedVariation (obj p hp).M 0) {z : (obj p hp).X}
    (hFull : W.V.FullMonodromyLie (obj p hp).smooth z) (hRank : ∀ x, W.V.monodromyDimension x = W.r)
    (hPeriod : W.V.data.p (whole (obj p hp).X) = d) (k : ℕ) :
    (origin.joint (obj p hp) W k).V.OpenPointBound := by
  let B := obj p hp
  let x := Classical.arbitrary (origin.power B k).X
  exact openPointBound_of_iso h _ _ (powerIso p hp k).symm (origin.joint B W k)
    (origin.joint_fullMonodromyLie B W hFull k x) (origin.joint_monodromyDimension_eq_rank B W hRank k)
    (B.ordinaryPower_immersive W (hPeriod.trans (dimension p hp).symm) k)

end AffinePrincipal
end
end ZilberPink.Coordinates
