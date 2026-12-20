import ZilberPink.BKUMain
import ZilberPink.MatchSpinSmall

/-!
# Pure integral instances of the conjecture with no conjectural premises
-/

namespace ZilberPink.Coordinates.BKU

open Function Set Filter
open scoped Topology
noncomputable section

open DomainQuotient

variable (B : ModelObj) {r : ℕ} (D : StalkVariation B.M r) (z : B.X) (Γ : Subgroup (RationalChange r))
    (hg : D.atlas.monodromyGroup z ≤ Γ) (hl : D.atlas.ArithmeticLevel B.smooth z Γ)
    (hp : IsProperMap (D.atlas.hodgePeriodMap hg B.smooth))

include hp hl

theorem small_or_full (h : r ≤ 3 ∨ D.atlas.data.p (whole B.X) = 0 ∨ D.atlas.data.a (whole B.X) ≤ 1 ∨
      D.atlas.data.p (whole B.X) = D.atlas.data.a (whole B.X)) :
    FiniteLocus (atypical D.atlas hg) ∧ ZilberPink.locus (atypical D.atlas hg) ≠ univ := by
  rw [atypical_eq D.atlas hg B.smooth hl.domain hp]
  exact ⟨finiteLocus_of_finite_max B.smooth.1 _ (analyticZilberPink_small_or_full B D z Γ hg hl h).finite_maximal,
    D.atlas.atypicalBySheaf_ne_univ (B:=B) hg hl.domain⟩

theorem of_finiteOptima (h : D.atlas.FiniteOptima) :
    FiniteLocus (atypical D.atlas hg) ∧ ZilberPink.locus (atypical D.atlas hg) ≠ univ := by
  rw [atypical_eq D.atlas hg B.smooth hl.domain hp,D.atlas.atypicalBySheaf_eq,
    D.atlas.atypicalByDimension_eq B.smooth hg hl.domain]
  exact (D.atlas.domainConclusion_of_finiteOptima B.smooth hg (D.atlas.domainGeometry B.smooth hg hl.domain) h).2

open Fuchsian.SpinSquare.Dimension

/-- Fixed factors are allowed. The bound on the orbit dimension
refers to the original system. -/
theorem split_ternary {x : B.X} (S : D.atlas.MonodromySplit B.smooth x)
    (h : TernaryIdeals (A:=B) S) (hi : NullIdeals (A:=B) S) (ha : D.atlas.data.a (whole B.X) ≤ 2) :
    FiniteLocus (atypical D.atlas hg) ∧ ZilberPink.locus (atypical D.atlas hg) ≠ univ :=
  of_finiteOptima B D z Γ hg hl hp (h.finite_le_two hi ha)

end
end ZilberPink.Coordinates.BKU
