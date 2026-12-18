import ZilberPink.CompactBasisCriterion
import ZilberPink.HodgeQuotient
import ZilberPink.PeriodFiniteness

/-!
# Finiteness in the generic Hodge domain

The universal proposition is open in this library. At the
indicated integral level, the real domain gives the same singular
classes as the polarized quotient, including in the presence of
finite stabilizers. The arithmetic estimates remain hypotheses.
-/

namespace ZilberPink.Coordinates

open Set

/-- Generic-domain formulation for integral isometries normalizing
the generic group. Only the part of the quotient met by the domain
enters the singular test. -/
def HodgeFiniteness : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [IrreducibleSpace X] (n : ℕ)
    (M : ProjectiveModel X n), M.Smooth →
    ∀ (r : ℕ) (V : Variation M r) (z : X) (Γ : Subgroup (RationalChange r))
      (hΓ : V.monodromyGroup z ≤ Γ),
      (∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u) →
      (∀ e ∈ Γ, e.integral) →
      (∀ e ∈ Γ, MapsTo e.act (V.genericGroup z) (V.genericGroup z)) →
      V.ChosenConclusion hΓ (V.hodgeSingular hΓ)

theorem PeriodFiniteness.hodge (h : PeriodFiniteness) : HodgeFiniteness := by
  intro X _ _ n M hs r V z Γ hΓ hQ hI hN
  rw [V.hodgeSingular_eq hΓ hQ hN hs]
  exact h X n M hs r V z Γ hΓ hQ hI

namespace Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r)
    {z : X} {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ)
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u)
    (hI : ∀ e ∈ Γ, e.integral) (hN : ∀ e ∈ Γ, MapsTo e.act (V.genericGroup z) (V.genericGroup z))
    (hs : M.Smooth)
include hQ hI hN hs

/-- Both atypical classes are empty in each of these cases. -/
theorem hodgeConclusion_of_small (h : r ≤ 3 ∨ V.data.p (whole X) = 0 ∨ V.data.a (whole X) ≤ 1) :
    V.chosenImageNumerical hΓ = ∅ ∧ V.chosenCombined hΓ (V.hodgeSingular hΓ) = ∅ ∧
      V.ChosenConclusion hΓ (V.hodgeSingular hΓ) := by
  rw [V.hodgeSingular_eq hΓ hQ hN hs]
  rcases h with hr | hp | ha
  · exact V.periodConclusion_low_rank hΓ hQ hI hs hr
  · exact V.periodConclusion_period_zero hΓ hQ hI hs hp
  · exact V.periodConclusion_domain_le_one hΓ hQ hI hN hs ha

/-- The compact size criterion in the generic domain quotient. -/
theorem hodgeConclusion_iff_boundedBasisHeights (hk : M.ClassicallyCompact) :
    V.ChosenConclusion hΓ (V.hodgeSingular hΓ) ↔
      V.BoundedBasisHeights z (V.chosenMaxima hΓ (V.hodgeSingular hΓ)) := by
  rw [V.hodgeSingular_eq hΓ hQ hN hs]
  exact V.periodConclusion_iff_boundedBasisHeights_compact hΓ hQ hI hs hk

end Variation

/-- A sufficient set of inputs only for the remaining cases. -/
theorem hodgeFiniteness_of_inputs
    (h : ∀ (X : Type) [TopologicalSpace X] [IrreducibleSpace X] (n : ℕ)
      (M : ProjectiveModel X n), M.Smooth →
      ∀ (r : ℕ) (V : Variation M r) (z : X) (Γ : Subgroup (RationalChange r))
        (hΓ : V.monodromyGroup z ≤ Γ),
        (∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u) →
        (∀ e ∈ Γ, e.integral) →
        (∀ e ∈ Γ, MapsTo e.act (V.genericGroup z) (V.genericGroup z)) →
        4 ≤ r → 0 < V.data.p (whole X) → 2 ≤ V.data.a (whole X) → V.PeriodInputs hΓ) :
    HodgeFiniteness := by
  intro X _ _ n M hs r V z Γ hΓ hQ hI hN
  by_cases hc : r ≤ 3 ∨ V.data.p (whole X) = 0 ∨ V.data.a (whole X) ≤ 1
  · exact (V.hodgeConclusion_of_small hΓ hQ hI hN hs hc).2.2
  have hp : 0 ≤ V.data.p (whole X) := Int.natCast_nonneg _
  rw [V.hodgeSingular_eq hΓ hQ hN hs]
  exact V.periodConclusion_of_inputs hΓ hQ hI hs
    (h X n M hs r V z Γ hΓ hQ hI hN (by omega) (by omega) (by omega))

end ZilberPink.Coordinates
