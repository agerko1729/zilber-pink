import ZilberPink.AffinePrincipalDimension
import ZilberPink.MovingImmersiveTests
import ZilberPink.OrbitBoundProjection

/-!
# The remaining bound on complements of affine hypersurfaces
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

/-- The polynomial may have arbitrary complex coefficients. Only a
generically immersive moving system and samples of its own fibers are tested. -/
def AffineMovingBound : Prop :=
  ∀ (d : ℕ) (p : PrimeChart.Pol d) (hp : p ≠ 0),
    let B := AffinePrincipal.obj p hp
    ∀ (W : WeightedVariation B.M 0) (z : B.X), W.V.FullMonodromyLie B.smooth z →
      4 ≤ W.r → (∀ x, W.V.monodromyDimension x = W.r) →
      0 < d → W.V.data.p (whole B.X) = d → (d : ℤ) < W.V.data.a (whole B.X) →
      ∀ L : List B.X, (W.withFrozen L).V.OpenOrbitBound

theorem AffineMovingBound.bound (h : AffineMovingBound) {d r : ℕ} {p : PrimeChart.Pol d}
    {hp : p ≠ 0} (V : Variation (AffinePrincipal.obj p hp).M r)
    (he : V.data.p (whole (AffinePrincipal.obj p hp).X) = sdim (whole (AffinePrincipal.obj p hp).X)) :
    V.OpenOrbitBound := by
  let B := AffinePrincipal.obj p hp
  have hd : V.data.p (whole B.X) = d := he.trans (AffinePrincipal.dimension p hp)
  by_cases hn : d = 0
  · exact Variation.openOrbitBound_small_or_full (Or.inr (Or.inl (by simp only [hn,Nat.cast_zero] at hd; exact hd)))
  obtain ⟨z⟩ := (inferInstance : Nonempty B.X)
  obtain ⟨D⟩ := V.exists_monodromySplit_smooth B.smooth z
  by_cases ha : (d : ℤ) < D.moving.variation.data.a (whole B.X)
  · have hr : 4 ≤ D.s := by
      by_contra! hh
      have ht := D.moving.variation.domain_le_one_low_rank (by omega) (whole B.X)
      omega
    apply D.bound_of_samples
    intro L _
    exact h d p hp D.moving.weighted z D.fullLie hr D.moving_rank_at (Nat.pos_of_ne_zero hn)
      ((congrFun D.moving_period _).trans hd) ha L
  have hh := D.numerical_empty_of_full_moving (hd.symm ▸ le_of_not_gt ha)
  apply Variation.openOrbitBound_of_numerical_nondense B.smooth
  simpa [hh,locus] using (Set.empty_ne_univ : (∅ : Set B.X) ≠ univ)
end
end ZilberPink.Coordinates
