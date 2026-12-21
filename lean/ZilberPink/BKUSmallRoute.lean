import ZilberPink.BKUJointObstruction
import ZilberPink.BKUReturnPointShort
import ZilberPink.PullbackZilberPink

/-!
# An exact arithmetic point test for regular pullbacks from small domains
-/

namespace ZilberPink.Coordinates.BKU

open Function Set Filter
open scoped Topology
noncomputable section

open WeightedVariation RankOneProducts

/-- The whole class of same-weight sums on stable smooth models
with arbitrary period-zero terms. Test at all admissible levels
after every regular pullback, also from complex models. -/
def SmallPullbacks : Prop :=
  ∀ (B : ModelObj) (_ : B.M.StableOverAlgebraics) (w : ℤ) (L : List (WeightedVariation B.M w)),
    (∀ U ∈ L, U.V.data.a (whole B.X) ≤ 1 ∨ U.V.data.p (whole B.X) = 0) →
      (sum L).V.PullbackZilberPink (A:=B)

theorem smallPullbacks_iff : SmallPullbacks ↔ ShortPointTest := by
  constructor
  · intro h
    apply jointTest_iff_short_points.mp
    apply jointTest_iff_finite_lists.mpr
    intro B hb L hL
    exact (sum L).V.pullbackZilberPink_iff.mp (h B hb 0 L fun U hu => .inl (hL U hu))
  intro h B hb w L hL
  exact (sum L).V.pullbackZilberPink_iff.mpr (h.finiteOptima hb L hL)

theorem smallPullbacks_of_arithmetic (h : PairProjector.ArithmeticEstimate) : SmallPullbacks := by
  apply smallPullbacks_iff.mpr
  apply FillingPointTest.short
  intro B hb L _ _ Y hy
  obtain ⟨D,hd,hn,he⟩ := (PairProjector.arithmetic_iff_estimate.mpr h).drops hb (sum L).V Y hy
  refine ⟨D,hd,hn.not_ge,fun x hx ha hr => ?_⟩
  exact he (point x) (singleton_subset_iff.mpr hx) ha (by rwa [Variation.source_defect_point]) rfl

theorem Conjecture.large_residual (h : Conjecture) :
    PairProjector.ArithmeticEstimate ∧ PairProjector.ResidualLargeEstimate :=
  PairProjector.rational_iff_large_residual.mp (conjecture_iff_analytic.mp h).rationalWholeTest.pointTest

theorem Conjecture.short_points (h : Conjecture) : ShortPointTest :=
  smallPullbacks_iff.mp (smallPullbacks_of_arithmetic h.large_residual.1)

/-- The general passage to complex parameters still requires
an independent input. Neither uniform estimate is assumed proved. -/
theorem iff_large_residual_of_traces (h : TubeModel.IntegralConjugateTraces) :
    Conjecture ↔ PairProjector.ArithmeticEstimate ∧ PairProjector.ResidualLargeEstimate :=
  (conjecture_iff_analytic.trans
    (TubeModel.analyticZilberPink_iff_rational_of_integral_traces h)).trans PairProjector.rational_iff_large_residual

theorem iff_large_residual_of_realizations (h : RemainingRealizations) :
    Conjecture ↔ PairProjector.ArithmeticEstimate ∧ PairProjector.ResidualLargeEstimate :=
  (iff_rational_of_realizations h).trans PairProjector.rational_iff_large_residual

end
end ZilberPink.Coordinates.BKU
