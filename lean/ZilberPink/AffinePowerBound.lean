import ZilberPink.AffinePowerJoint

/-!
# Testing the open orbit bound on single affine complements
-/

namespace ZilberPink.Coordinates

open Set ModelObj
noncomputable section

/-- Only the given variation is tested. The rank conditions refer to the whole base
and to the algebraic monodromy at each point. -/
def AffineSingleBound : Prop :=
  ∀ (d : ℕ) (p : PrimeChart.Pol d) (hp : p ≠ 0),
    let B := AffinePrincipal.obj p hp
    ∀ (W : WeightedVariation B.M 0) (z : B.X), W.V.FullMonodromyLie B.smooth z →
      4 ≤ W.r → (∀ x, W.V.monodromyDimension x = W.r) →
      0 < d → W.V.data.p (whole B.X) = d → (d : ℤ) < W.V.data.a (whole B.X) →
      W.V.OpenOrbitBound

namespace AffinePrincipal

section

variable {d : ℕ} (p : PrimeChart.Pol d) (hp : p ≠ 0)

theorem range_of_iso {B : ModelObj} (F : RegularIso (obj p hp) B)
    (W : WeightedVariation B.M 0) {z : B.X} (hFull : W.V.FullMonodromyLie B.smooth z)
    (hRank : ∀ x, W.V.monodromyDimension x = W.r) (hPeriod : W.V.data.p (whole B.X) = sdim (whole B.X)) :
    let A := obj p hp
    let V := WeightedVariation.pullback F.regular W
    V.V.OpenOrbitBound ∨ ∃ y, V.V.FullMonodromyLie A.smooth y ∧ 4 ≤ V.r ∧
      (∀ x, V.V.monodromyDimension x = V.r) ∧ 0 < d ∧ V.V.data.p (whole A.X) = d ∧
      (d:ℤ) < V.V.data.a (whole A.X) := by
  let A := obj p hp
  let V := WeightedVariation.pullback F.regular W
  change V.V.OpenOrbitBound ∨ _
  have he : V.V.data.p (whole A.X) = d := by
    change (W.V.pullback F.regular).data.p (whole A.X) = _
    rw [W.V.pullback_period F.regular B.smooth,F.regular.imageClosure_whole F.map.surjective.denseRange,
      hPeriod,← F.dimension,dimension]
  by_cases hd : 0 < d
  swap
  · left
    have hh : V.V.data.p (whole A.X) = 0 := by omega
    exact Variation.openOrbitBound_small_or_full (Or.inr (Or.inl hh))
  by_cases hr : 4 ≤ V.r
  swap
  · left
    exact Variation.openOrbitBound_small_or_full (Or.inl (by omega))
  by_cases ha : (d : ℤ) < V.V.data.a (whole A.X)
  swap
  · left
    have hu := V.V.period_le_domain (whole A.X)
    have hh : V.V.data.p (whole A.X) = V.V.data.a (whole A.X) := by omega
    exact Variation.openOrbitBound_small_or_full (Or.inr (Or.inr (Or.inr hh)))
  let y := F.map.symm z
  have hm : V.V.FullMonodromyLie A.smooth y :=
    (W.V.pullback_fullMonodromyLie_iff F.regular B.smooth A.smooth F.map.surjective F.covering F.finite y).mpr
      (hFull.at_point _)
  refine Or.inr ⟨y,hm,hr,?_,hd,he,ha⟩
  intro x
  change (W.V.pullback F.regular).monodromyDimension x = W.r
  rw [Variation.monodromyDimension,W.V.pullback_monodromy_lie F.regular F.covering F.finite]
  exact hRank _

end

variable (h : AffineSingleBound) {d : ℕ} (p : PrimeChart.Pol d) (hp : p ≠ 0)
include h

theorem openOrbitBound_of_iso {B : ModelObj} (F : RegularIso (obj p hp) B)
    (W : WeightedVariation B.M 0) {z : B.X} (hFull : W.V.FullMonodromyLie B.smooth z)
    (hRank : ∀ x, W.V.monodromyDimension x = W.r) (hPeriod : W.V.data.p (whole B.X) = sdim (whole B.X)) :
    W.V.OpenOrbitBound := by
  apply F.openOrbitBound
  rcases range_of_iso p hp F W hFull hRank hPeriod with hu | ⟨y,hm,hr,hg,hd,he,ha⟩
  · exact hu
  exact h d p hp _ y hm hr hg hd he ha

theorem ordinaryPower_openOrbitBound (W : WeightedVariation (obj p hp).M 0) {z : (obj p hp).X}
    (hFull : W.V.FullMonodromyLie (obj p hp).smooth z) (hRank : ∀ x, W.V.monodromyDimension x = W.r)
    (hPeriod : W.V.data.p (whole (obj p hp).X) = d) (k : ℕ) :
    (origin.joint (obj p hp) W k).V.OpenOrbitBound := by
  let B := obj p hp
  let x := Classical.arbitrary (origin.power B k).X
  exact openOrbitBound_of_iso h _ _ (powerIso p hp k).symm (origin.joint B W k)
    (origin.joint_fullMonodromyLie B W hFull k x) (origin.joint_monodromyDimension_eq_rank B W hRank k)
    (B.ordinaryPower_immersive W (hPeriod.trans (dimension p hp).symm) k)

end AffinePrincipal
end
end ZilberPink.Coordinates
