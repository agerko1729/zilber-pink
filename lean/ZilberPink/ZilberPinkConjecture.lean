import ZilberPink.AtypicalByDimension
import ZilberPink.ZilberPinkReduction

/-!
# Zilber–Pink for pure integral variations in local coordinates
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

/-- Finite union at a fixed arithmetic level. The period defect uses
dimensions witnessed by regular complex analytic germs. Specialness
compares generic Mumford–Tate groups by parallel transport.
The singularity test uses the classical closure of the entire base image. -/
def ZilberPinkConjecture : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [IrreducibleSpace X] (n : ℕ)
    (M : ProjectiveModel X n) (hs : M.Smooth)
    (r : ℕ) (V : Variation M r) (z : X) (Γ : Subgroup (RationalChange r))
    (hΓ : V.monodromyGroup z ≤ Γ), V.ArithmeticLevel hs z Γ →
      FiniteUnion (V.atypicalByDimension hΓ)

theorem zilberPink_iff_atypicalLocus : ZilberPinkConjecture ↔ AtypicalLocusConjecture := by
  constructor
  · intro h X _ _ n M hs r V z Γ hΓ hl
    rw [← V.atypicalByDimension_eq hs hΓ hl.domain]
    exact h X n M hs r V z Γ hΓ hl
  intro h X _ _ n M hs r V z Γ hΓ hl
  rw [V.atypicalByDimension_eq hs hΓ hl.domain]
  exact h X n M hs r V z Γ hΓ hl

/-- Conditional on the realization and estimates on ordinary powers. -/
theorem zilberPink_of_jets (h : CurveAndHigherJetTests) : ZilberPinkConjecture :=
  zilberPink_iff_atypicalLocus.mpr (atypicalLocus_of_jets h)

namespace Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) {z : X} {Γ : Subgroup (RationalChange r)}
    (hΓ : V.monodromyGroup z ≤ Γ) (hl : V.ArithmeticLevel hs z Γ)

include hs hl in
/-- Unconditional cases. No compactness, neatness or arithmetic
realization of the variation is required. -/
theorem zilberPink_small_or_full
    (h : r ≤ 3 ∨ V.data.p (whole X) = 0 ∨ V.data.a (whole X) ≤ 1 ∨
      V.data.p (whole X) = V.data.a (whole X)) : FiniteUnion (V.atypicalByDimension hΓ) := by
  rw [V.atypicalByDimension_eq hs hΓ hl.domain]
  by_cases hp : V.data.p (whole X) = V.data.a (whole X)
  · exact V.finiteUnion_full hs hΓ hl.domain hp
  apply V.finiteUnion_small hs hΓ hl
  rcases h with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  exact (hp h).elim

end Variation
end
end ZilberPink.Coordinates
