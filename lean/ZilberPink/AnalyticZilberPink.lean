import ZilberPink.PeriodSheafAtypical
import ZilberPink.IntegralZilberPink

/-!
# Zilber–Pink with integral local systems and reduced analytic function sheaves
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

/-- The input has an abelian sheaf of integral lattices. The output
tests local coordinates for the sheaves on the generic domain slices
and period closures. -/
def AnalyticZilberPink : Prop :=
  ∀ (B : ModelObj) (r : ℕ) (D : StalkVariation B.M r) (z : B.X) (Γ : Subgroup (RationalChange r))
    (hg : D.atlas.monodromyGroup z ≤ Γ) (hl : D.atlas.ArithmeticLevel B.smooth z Γ),
      FiniteUnion (D.atlas.atypicalBySheaf B.smooth hg hl.domain)

theorem analyticZilberPink_iff_integral : AnalyticZilberPink ↔ IntegralZilberPink := by
  simp only [AnalyticZilberPink,IntegralZilberPink,Variation.atypicalBySheaf_eq]

/-- Both universal statements remain unproved. -/
theorem analyticZilberPink_iff_moving : AnalyticZilberPink ↔ MovingGenericBound :=
  analyticZilberPink_iff_integral.trans integralZilberPink_iff_moving

/-- Conditional on the moving realization and estimates. -/
theorem analyticZilberPink_of_jets (h : MovingJetTests) : AnalyticZilberPink :=
  analyticZilberPink_iff_integral.mpr (integralZilberPink_of_jets h)

theorem analyticZilberPink_small_or_full (B : ModelObj) {r : ℕ} (D : StalkVariation B.M r)
    (z : B.X) (Γ : Subgroup (RationalChange r)) (hΓ : D.atlas.monodromyGroup z ≤ Γ)
    (hl : D.atlas.ArithmeticLevel B.smooth z Γ)
    (h : r ≤ 3 ∨ D.atlas.data.p (whole B.X) = 0 ∨ D.atlas.data.a (whole B.X) ≤ 1 ∨
      D.atlas.data.p (whole B.X) = D.atlas.data.a (whole B.X)) :
    FiniteUnion (D.atlas.atypicalBySheaf B.smooth hΓ hl.domain) := by
  rw [Variation.atypicalBySheaf_eq]
  exact integralZilberPink_small_or_full B D z Γ hΓ hl h
end
end ZilberPink.Coordinates
