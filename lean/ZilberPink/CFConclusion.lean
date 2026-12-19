import ZilberPink.CFRealization
import ZilberPink.ArithmeticReduction
import ZilberPink.CompactImageAlgebraicity

/-!
# Finiteness from arithmetic inputs on external powers

This implication uses no assumed fiber power laws or component
bounds. The general arithmetic realization and finiteness on
its arithmetic powers are open. The additional hypotheses on
noncompact bases are listed separately.
-/

namespace ZilberPink.Coordinates

open Set

namespace Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r) (hs : M.Smooth)
    {z : X} {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ)

/-- The transport and singular-image conditions on the original
base. They hold automatically on a smooth compact base. -/
def DomainGeometry : Prop :=
  V.ClosedTransported ∧ IsClosed (V.chosenPeriodMap hΓ ⁻¹' V.hodgeSingular hΓ) ∧
    V.chosenPeriodMap hΓ ⁻¹' V.hodgeSingular hΓ ≠ univ

theorem domainGeometry_compact (hl : V.DomainLevel hs z Γ) (hk : M.ClassicallyCompact) :
    V.DomainGeometry hΓ :=
  ⟨V.closedTransported_of_projective hs.2 hk.projective,
    V.isClosed_domainSingular_preimage_compact hs hΓ hl hk,
    V.domainSingular_preimage_ne_univ_compact hs hΓ hl hk⟩

include hs in
theorem domainConclusion_of_finiteOptima (hg : V.DomainGeometry hΓ) (h : V.FiniteOptima) :
    V.ChosenConclusion hΓ (V.hodgeSingular hΓ) := by
  have he : inside (Set.univ : Set X) = univ := eq_univ_of_forall fun _ => subset_univ _
  exact V.chosenConclusion_of_finite_optima hΓ hs hg.1 hg.2.2 (he ▸ h _ isClosed_univ) (h _ hg.2.1)

theorem domainConclusion_of_powerRealization (hl : V.DomainLevel hs z Γ)
    (hg : ¬ M.ClassicallyCompact → V.DomainGeometry hΓ)
    (R : V.PowerRealization) (h : R.B.ArithmeticPowerFinite R.W) :
    V.ChosenConclusion hΓ (V.hodgeSingular hΓ) := by
  refine V.domainConclusion_of_finiteOptima hs hΓ ?_ (R.finiteOptima hs h)
  by_cases hk : M.ClassicallyCompact
  · exact V.domainGeometry_compact hs hΓ hl hk
  · exact hg hk

end Variation

/-- Open sufficient hypothesis for the cases outside the
unconditional range. The stable variation, its Hodge quotient
and the constant contribution may depend on the input
variation. Only the singular preimage involves the level. -/
def PowerInputs : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [IrreducibleSpace X] (n : ℕ)
    (M : ProjectiveModel X n) (hs : M.Smooth)
    (r : ℕ) (V : Variation M r),
    4 ≤ r → 0 < V.data.p (whole X) → 2 ≤ V.data.a (whole X) →
    (M.ClassicallyCompact → V.data.p (whole X) < V.data.a (whole X)) →
      (∃ R : V.PowerRealization, R.B.ArithmeticPowerFinite R.W) ∧
        (¬ M.ClassicallyCompact → ∀ (z : X) (Γ : Subgroup (RationalChange r))
          (hΓ : V.monodromyGroup z ≤ Γ), V.ArithmeticLevel hs z Γ → V.DomainGeometry hΓ)

theorem arithmeticFiniteness_of_powerInputs (h : PowerInputs) : ArithmeticFiniteness := by
  apply arithmeticFiniteness_iff_integral.mpr
  intro X _ _ n M hs r V z Γ hΓ hl hQ _ hr hp ha hk
  obtain ⟨⟨R, hf⟩, hg⟩ := h X n M hs r V hr hp ha hk
  rw [← V.hodgeSingular_eq hΓ hQ (V.normalizes_of_preserves_domain hs z hl.1) hs]
  exact V.domainConclusion_of_powerRealization hs hΓ hl.domain (fun hn => hg hn z Γ hΓ hl) R hf

end ZilberPink.Coordinates
