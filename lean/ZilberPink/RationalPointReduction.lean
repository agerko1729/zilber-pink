import ZilberPink.RecordClosedInput
import ZilberPink.RecordRelative
import ZilberPink.AmplifyLine

/-!
# Optimal singletons on rational opens suffice for all complex inputs on arithmetic bases
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open AffinePrincipal AffinePrincipal.Incidence

theorem AffinePrincipal.Incidence.Amplifier.exists_for (w : ℂ) (k : ℕ) : Nonempty (Amplifier w k) := by
  obtain ⟨q,hq,hw,W,h⟩ := exists_amplification (fun _ => w) k
  exact ⟨⟨q,hq,hw,W,h⟩⟩

theorem RationalPointTest.finiteOptima (h : RationalPointTest) {d r : ℕ}
    (q : RationalPolynomial d) (hq : q ≠ 0) (V : Variation (openObj q hq).M r) : V.FiniteOptima := by
  apply V.weightOneRealization_finiteOptima.mp
  apply V.weightOneRealization.V.finiteOptima_iff_relativePoints.mpr
  intro Y _
  obtain ⟨R⟩ := exists_recording Y
  let K : R.amplifiers := fun j => Classical.choice (Amplifier.exists_for (R.target j) (R.dim+1))
  exact R.not_dense K V.weightOneRealization h

theorem RationalPointTest.whole (h : RationalPointTest) : RationalWholeTest :=
  fun _ q hq W => h.finiteOptima q hq W.V _ isClosed_univ

/-- Both sides are unproved. No arithmetic hypothesis is imposed on
the constant Hodge structures in the rational-base test. -/
theorem rationalWholeTest_iff_points : RationalWholeTest ↔ RationalPointTest :=
  ⟨RationalWholeTest.pointTest,RationalPointTest.whole⟩

theorem rationalWholeTest_iff_pointHeight : RationalWholeTest ↔
    ∀ E : EmbeddedSystem, E.RationalBase → ∃ H, ∀ x ∈ E.optimalPoints, E.V.intrinsicHeight (point x) ≤ H := by
  simp only [rationalWholeTest_iff_points,RationalPointTest,EmbeddedSystem.finite_optimal_iff_height]

theorem analyticZilberPink_iff_rationalPoints (h : ComplexAffineRealizations) :
    AnalyticZilberPink ↔ RationalPointTest :=
  (analyticZilberPink_iff_rational h).trans rationalWholeTest_iff_points
end
end ZilberPink.Coordinates
