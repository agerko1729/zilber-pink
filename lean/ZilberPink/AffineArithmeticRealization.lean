import ZilberPink.AffineArithmeticConclusion

/-!
# Separating complex realization on affine complements from the rational test
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

/-- This existence assertion is required only for systems on affine
complements with nonalgebraic coefficients. It is unproved. -/
def ComplexAffineRealizations : Prop :=
  ∀ (d : ℕ) (p : PrimeChart.Pol d) (hp : p ≠ 0),
    ¬ PrimeChart.ArithmeticProjection.Algebraic p →
    let B := AffinePrincipal.obj p hp
    ∀ (W : WeightedVariation B.M 0) (z : B.X), W.V.FullMonodromyLie B.smooth z →
      4 ≤ W.r → (∀ x, W.V.monodromyDimension x = W.r) →
      0 < d → W.V.data.p (whole B.X) = d → (d : ℤ) < W.V.data.a (whole B.X) →
      Nonempty (W.V.MovingLoopRealization B.smooth)

theorem ComplexAffineRealizations.bound (h : ComplexAffineRealizations) (a : RationalWholeTest) {d r : ℕ} {p : PrimeChart.Pol d}
    {hp : p ≠ 0} (V : Variation (AffinePrincipal.obj p hp).M r)
    (he : V.data.p (whole (AffinePrincipal.obj p hp).X) = sdim (whole (AffinePrincipal.obj p hp).X)) :
    V.OpenOrbitBound := by
  let B := AffinePrincipal.obj p hp
  apply Variation.openOrbitBound_of_numerical_nondense B.smooth
  by_cases hb : PrimeChart.ArithmeticProjection.Algebraic p
  · exact V.numerical_nondense_of_finiteOptima (a.finiteOptima B (AffinePrincipal.stable p hb hp) V)
  have hd : V.data.p (whole B.X) = d := he.trans (AffinePrincipal.dimension p hp)
  by_cases hn : d = 0
  · have h₀ : V.data.p (whole B.X) = 0 := by simpa only [hn,Nat.cast_zero] using hd
    exact (Variation.openOrbitBound_small_or_full (Or.inr (Or.inl h₀))).nondense he
  obtain ⟨z⟩ := (inferInstance : Nonempty B.X)
  obtain ⟨D⟩ := V.exists_monodromySplit_smooth B.smooth z
  by_cases ha : (d : ℤ) < D.moving.variation.data.a (whole B.X)
  · have hr : 4 ≤ D.s := by
      by_contra! hh
      have ht := D.moving.variation.domain_le_one_low_rank (by omega) (whole B.X)
      omega
    obtain ⟨R⟩ := h d p hp hb D.moving.weighted z D.fullLie hr D.moving_rank_at (Nat.pos_of_ne_zero hn)
      ((congrFun D.moving_period _).trans hd) ha
    exact V.numerical_nondense_of_finiteOptima (D.finiteOptima_of_movingRealization R (a.joint R.B R.stable R.W))
  have hh := D.numerical_empty_of_full_moving (hd.symm ▸ le_of_not_gt ha)
  simpa [hh,locus] using (Set.empty_ne_univ : (∅ : Set B.X) ≠ univ)

/-- Conditional. Neither realization nor the rational test is asserted. -/
theorem analyticZilberPink_of_affine (hr : ComplexAffineRealizations) (ha : RationalWholeTest) :
    AnalyticZilberPink := by
  apply analyticZilberPink_iff_moving.mpr
  apply zilberPink_iff_moving_generic_bound.mp
  apply zilberPink_iff_immersive_nondensity.mpr
  intro B r V _ _ he _ _ _
  obtain ⟨d,⟨G⟩⟩ := B.M.exists_coverProjection
  exact (G.bound_of_target V he (fun _ W _ hw => hr.bound ha W hw)).nondense he

theorem analyticZilberPink_iff_rational (hr : ComplexAffineRealizations) :
    AnalyticZilberPink ↔ RationalWholeTest :=
  ⟨AnalyticZilberPink.rationalWholeTest,analyticZilberPink_of_affine hr⟩
end
end ZilberPink.Coordinates
