import ZilberPink.LegendreAlgebraicity
import ZilberPink.LegendreAnalyticExample

/-!
# Every transcendental slope has just one numerical exception
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}

namespace Dilation

open AffineLine
variable {c : ℂ}

theorem bad_algebraic (h : c ∈ bad) : IsAlgebraic ℚ c := by
  rcases h with h | ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
  · rw [h]
    exact isAlgebraic_zero
  have ht : IsAlgebraic ℚ v := by
    change v ∈ insert 0 (insert 1 exceptional) at hv
    rcases hv with h | h | h
    · exact h.symm ▸ isAlgebraic_zero
    · exact h.symm ▸ isAlgebraic_one
    · exact exceptional_algebraic h
  have hj := exceptional_algebraic half_exceptional
  change IsAlgebraic ℚ ((v-1/2)/(u-1/2))
  rw [div_eq_mul_inv]
  exact (ht.sub hj).mul ((exceptional_algebraic hu).sub hj).inv

theorem good_of_transcendental (h : Transcendental ℚ c) : c ∉ bad :=
  fun he => h (bad_algebraic he)

theorem transcendental_locus (h : Transcendental ℚ c) (hn : c ≠ 0) :
    locus (integral hn).atlas.data.numerical = {center hn} :=
  (integral_ranks (good_of_transcendental h)).2.2

theorem transcendental_zilberPink (h : Transcendental ℚ c) (hn : c ≠ 0)
    (z : (curveModel c).X) (Γ : Subgroup (RationalChange 4))
    (hg : (integral hn).atlas.monodromyGroup z ≤ Γ) (hl : (integral hn).atlas.ArithmeticLevel (smooth _) z Γ) :
    center hn ∈ locus ((integral hn).atlas.atypicalBySheaf (smooth _) hg hl.domain) ∧
      FiniteUnion ((integral hn).atlas.atypicalBySheaf (smooth _) hg hl.domain) :=
  analytic_finite (good_of_transcendental h) z Γ hg hl

end Dilation
end
end ZilberPink.Legendre
