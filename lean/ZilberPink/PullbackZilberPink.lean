import ZilberPink.NumericalNonDensity
import ZilberPink.PeriodSheafAtypical

/-!
# The finite-union conjecture for pullbacks of one variation
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace Variation

variable {A : ModelObj} {r : ℕ} (V : Variation A.M r)

/-- Fix the target and rank. Both tests use the arithmetic level of the pullback,
which need not have the generic group of the original variation. -/
def PullbackZilberPink : Prop :=
  ∀ (B : ModelObj) (f : B.X → A.X) (hf : B.M.RegularInCharts A.M f)
    (z : B.X) (Γ : Subgroup (RationalChange r)) (hΓ : (V.pullback hf).monodromyGroup z ≤ Γ)
    (hl : (V.pullback hf).ArithmeticLevel B.smooth z Γ),
    FiniteUnion ((V.pullback hf).atypicalBySheaf B.smooth hΓ hl.domain)

theorem pullbackZilberPink_iff : V.PullbackZilberPink ↔ V.FiniteOptima := by
  constructor
  · intro h
    apply V.finiteOptima_of_nondense_pieces
    intro C
    obtain ⟨S⟩ := A.exists_smoothPiece C
    let U := V.pullback S.regular
    obtain ⟨z⟩ := (inferInstance : Nonempty S.B.X)
    obtain ⟨Γ,hΓ,hl⟩ := U.exists_arithmeticLevel S.B.smooth z
    refine ⟨S,U.nondense_of_combined hΓ hl.domain ?_⟩
    rw [← U.atypicalByDimension_eq S.B.smooth hΓ hl.domain,← U.atypicalBySheaf_eq S.B.smooth hΓ hl.domain]
    exact h S.B _ S.regular z Γ hΓ hl
  intro h B f hf z Γ hΓ hl
  rw [atypicalBySheaf_eq,atypicalByDimension_eq _ B.smooth hΓ hl.domain]
  exact ((V.pullback hf).chosen_of_finiteOptima B.smooth hΓ hl.domain
    (h.regular_pullback hf A.smooth)).2.1.finiteUnion

/-- Finiteness on only the irreducible image closures suffices for this pullback. -/
theorem finiteOptima_pullback_of_images {B : ModelObj} {f : B.X → A.X} (hf : B.M.RegularInCharts A.M f)
    (h : ∀ Z : Subvariety B.X, (optima V.data.e (inside (hf.imageClosure Z : Set A.X))).Finite) :
    (V.pullback hf).FiniteOptima := by
  intro Y hY
  have ht := hf.pullback_induction V A.smooth (Allowed := fun _ => True) (P := fun _ => True)
    (Q := fun _ => True) (fun _ _ _ _ _ => trivial) (fun Z _ => ⟨hf.exceptional_lt Z,trivial⟩)
    (fun Z _ => ⟨h Z,fun _ _ => trivial⟩) (fun _ _ _ _ _ _ => trivial) hY trivial
  exact ht.1

end Variation
end
end ZilberPink.Coordinates
