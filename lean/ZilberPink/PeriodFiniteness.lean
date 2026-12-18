import ZilberPink.CompactPeriodSingular
import ZilberPink.PeriodModel
import ZilberPink.QuotientFiniteness
import ZilberPink.SmoothOrbit

/-!
# Finiteness in the polarized quotient

Both atypical classes are tested in the chosen quotient. At
finite stabilizers we test holomorphic functions on the quotient.
The universal proposition below is unproved in general.
-/

namespace ZilberPink.Coordinates

open Set

/-- Coordinate formulation for groups of integral isometries.
No assumption of arithmeticity or torsion-freeness. -/
def PeriodFiniteness : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [IrreducibleSpace X] (n : ℕ)
    (M : ProjectiveModel X n), M.Smooth →
    ∀ (r : ℕ) (V : Variation M r) (z : X) (Γ : Subgroup (RationalChange r))
      (hΓ : V.monodromyGroup z ≤ Γ),
      (∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u) →
      (∀ e ∈ Γ, e.integral) →
      V.ChosenConclusion hΓ (V.periodSingular hΓ)

theorem PeriodFiniteness.torsionFree (h : PeriodFiniteness) : TorsionFreeFiniteness := by
  intro X _ _ n M hs r V z Γ hΓ hQ hI hfree
  rw [← V.periodSingular_eq_of_torsionFree hΓ hQ hI hfree]
  exact h X n M hs r V z Γ hΓ hQ hI

namespace Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r)
    {z : X} {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ)

/-- The geometric obligations depend on compactness and period
rank. The arithmetic families refer to the finite list for
the singular preimage. -/
structure PeriodInputs : Prop where
  algebraicity : ¬ M.ClassicallyCompact → V.ClosedTransported
  proper : ¬ M.ClassicallyCompact → V.chosenPeriodMap hΓ ⁻¹' V.periodSingular hΓ ≠ univ
  closed : ¬ M.ClassicallyCompact ∨ 2 ≤ V.data.p (whole X) →
    IsClosed (V.chosenPeriodMap hΓ ⁻¹' V.periodSingular hΓ)
  families : ∀ W ∈ V.comparisonLoci (V.chosenPeriodMap hΓ ⁻¹' V.periodSingular hΓ),
    Nonempty (ComparisonFamily V (W : Set X))

variable (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u)
    (hI : ∀ e ∈ Γ, e.integral)

include hQ hI in
theorem periodConclusion_of_inputs (hs : M.Smooth) (h : V.PeriodInputs hΓ) :
    V.ChosenConclusion hΓ (V.periodSingular hΓ) := by
  by_cases hk : M.ClassicallyCompact
  · refine V.chosenConclusion_of_comparisonLoci hΓ hs (V.closedTransported_of_projective hs.2 hk.projective)
      ?_ (V.periodSingular_preimage_ne_univ_compact hΓ hQ hI hs hk) h.families
    by_cases hp : V.data.p (whole X) ≤ 1
    · exact V.isClosed_periodSingular_preimage_compact_curve hΓ hQ hI hs hk hp
    · exact h.closed (Or.inr (by omega))
  · exact V.chosenConclusion_of_comparisonLoci hΓ hs (h.algebraicity hk) (h.closed (Or.inl hk))
      (h.proper hk) h.families

/-- The orbit drop in the finite comparison list forces
positive period rank, even on singular components. -/
theorem period_pos_of_comparisonLoci (hs : M.Smooth) {A : Set X} {Y : Subvariety X}
    (hY : Y ∈ V.comparisonLoci A) : 0 < V.data.p Y := by
  have hn : 0 ≤ V.data.p Y := Int.natCast_nonneg _
  by_contra! he
  obtain ⟨x, hx, hh⟩ := hY.2
  have hg := V.dimPointLie_eq_of_period_zero_smooth hs (le_antisymm he hn) hx
  have ha := (V.max_orbit_iff_max_group_smooth hs hx).mpr hg
  omega

include hQ hI in
/-- When the compact source has period rank at most one,
a comparison family on the base alone suffices. -/
theorem periodConclusion_compact_curve_of_family (hs : M.Smooth) (hk : M.ClassicallyCompact)
    (hp : V.data.p (whole X) ≤ 1) (hf : Nonempty (ComparisonFamily V univ)) :
    V.ChosenConclusion hΓ (V.periodSingular hΓ) := by
  have hA := V.isClosed_periodSingular_preimage_compact_curve hΓ hQ hI hs hk hp
  have hn := V.periodSingular_preimage_ne_univ_compact hΓ hQ hI hs hk
  refine V.chosenConclusion_of_comparisonLoci hΓ hs (V.closedTransported_of_projective hs.2 hk.projective)
    hA hn ?_
  intro Y hY
  rcases hY.1 with rfl | hm
  · exact hf
  have hh := V.period_pos_of_comparisonLoci hs hY
  have hl := V.period_lt_of_chosen_preimage hΓ hs hA hn hm.1
  omega

end Variation

/-- The implication uses no inputs in low rank or period rank
zero. The quantified hypothesis in higher rank is open. -/
theorem periodFiniteness_of_inputs
    (h : ∀ (X : Type) [TopologicalSpace X] [IrreducibleSpace X] (n : ℕ)
      (M : ProjectiveModel X n), M.Smooth →
      ∀ (r : ℕ) (V : Variation M r) (z : X) (Γ : Subgroup (RationalChange r))
        (hΓ : V.monodromyGroup z ≤ Γ),
        (∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u) →
        (∀ e ∈ Γ, e.integral) →
        4 ≤ r → 0 < V.data.p (whole X) → V.PeriodInputs hΓ) :
    PeriodFiniteness := by
  intro X _ _ n M hs r V z Γ hΓ hQ hI
  by_cases hr : r ≤ 3
  · exact (V.periodConclusion_low_rank hΓ hQ hI hs hr).2.2
  by_cases hp : V.data.p (whole X) = 0
  · exact (V.periodConclusion_period_zero hΓ hQ hI hs hp).2.2
  have hn : 0 ≤ V.data.p (whole X) := Int.natCast_nonneg _
  exact V.periodConclusion_of_inputs hΓ hQ hI hs (h X n M hs r V z Γ hΓ hQ hI (by omega) (by omega))

end ZilberPink.Coordinates