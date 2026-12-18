import ZilberPink.ClosureModel

/-!
# The finiteness question with a quotient singularity test

The group is chosen in the reference lattice. Its hypotheses
give open slice charts with holomorphic transitions. The numerical
test uses the marked period and real orbit ranks. The second test
uses the closure of the image in this particular quotient.
-/

namespace ZilberPink.Coordinates

open Set

/-- Universal formulation in the coordinate model for torsion-free
groups of integral isometries. Unproved in general. -/
def TorsionFreeFiniteness : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [IrreducibleSpace X] (n : ℕ)
    (M : ProjectiveModel X n), M.Smooth →
    ∀ (r : ℕ) (V : Variation M r) (z : X) (Γ : Subgroup (RationalChange r))
      (hΓ : V.monodromyGroup z ≤ Γ),
      (∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u) →
      (∀ e ∈ Γ, e.integral) → (∀ e ∈ Γ, IsOfFinOrder e → e = 1) →
      V.ChosenConclusion hΓ (V.closureSingular hΓ)

namespace Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r)
    {z : X} {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ)

/-- Sufficient data for the closure test. The arithmetic families
are required only on a finite list for this test. -/
structure ClosureInputs : Prop where
  algebraicity : V.ClosedTransported
  closed : IsClosed (V.chosenPeriodMap hΓ ⁻¹' V.closureSingular hΓ)
  proper : V.chosenPeriodMap hΓ ⁻¹' V.closureSingular hΓ ≠ univ
  families : ∀ W ∈ V.comparisonLoci (V.chosenPeriodMap hΓ ⁻¹' V.closureSingular hΓ),
    Nonempty (ComparisonFamily V (W : Set X))

theorem closureConclusion_of_inputs (hs : M.Smooth) (h : V.ClosureInputs hΓ) :
    V.ChosenConclusion hΓ (V.closureSingular hΓ) :=
  V.chosenConclusion_of_comparisonLoci hΓ hs h.algebraicity h.closed h.proper h.families

end Variation

/-- The implication uses no inputs in low rank or period rank
zero. The quantified hypothesis in higher rank is open. -/
theorem torsionFreeFiniteness_of_inputs
    (h : ∀ (X : Type) [TopologicalSpace X] [IrreducibleSpace X] (n : ℕ)
      (M : ProjectiveModel X n), M.Smooth →
      ∀ (r : ℕ) (V : Variation M r) (z : X) (Γ : Subgroup (RationalChange r))
        (hΓ : V.monodromyGroup z ≤ Γ),
        (∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u) →
        (∀ e ∈ Γ, e.integral) → (∀ e ∈ Γ, IsOfFinOrder e → e = 1) →
        4 ≤ r → 0 < V.data.p (whole X) → V.ClosureInputs hΓ) :
    TorsionFreeFiniteness := by
  intro X _ _ n M hs r V z Γ hΓ hQ hI hfree
  by_cases hr : r ≤ 3
  · exact (V.closureConclusion_low_rank hΓ hQ hI hfree hs hr).2.2
  by_cases hp : V.data.p (whole X) = 0
  · exact (V.closureConclusion_period_zero hΓ hQ hI hfree hs hp).2.2
  have hn : 0 ≤ V.data.p (whole X) := Int.natCast_nonneg _
  exact V.closureConclusion_of_inputs hΓ hs (h X n M hs r V z Γ hΓ hQ hI hfree (by omega) (by omega))

end ZilberPink.Coordinates