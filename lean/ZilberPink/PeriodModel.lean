import ZilberPink.CompactPeriodImage
import ZilberPink.PeriodSingular
import ZilberPink.QuotientModelGerm

/-!
# Comparison at the periods attained on the base

To recover the singular preimage it suffices to have a
Zariski-continuous dominant map into a model with matching
germs of the period-image closure at the specified points.
This implication allows stabilizers. Existence of the model
and the analytic germ comparisons is open in general.
-/

namespace ZilberPink.Coordinates.Variation

open Set PolarizedQuotient

variable {X Y : Type} [TopologicalSpace X] [IrreducibleSpace X]
    [TopologicalSpace Y] [IrreducibleSpace Y] {n m r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r)
    {z : X} {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ)
    (N : ProjectiveModel Y m)

/-- The model maps need only identify the pointed subset germs
and their relative holomorphic functions. No singular set or
finiteness premise occurs in this record. -/
structure PeriodModel where
  f : X → Y
  continuous : Continuous f
  dense : DenseRange f
  germs : ∀ x, ∃ j, N.rep (f x) j ≠ 0 ∧
    ModelGerm (closure (V.polarizedPeriodImage hΓ (whole X))) (V.polarizedPeriodMap hΓ (M.point x))
      (N.affinePiece j (whole Y)) (N.chart j (f x))

namespace PeriodModel

variable {V hΓ N} (D : V.PeriodModel hΓ N)
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u)

include hQ

theorem preimage : V.chosenPeriodMap hΓ ⁻¹' V.periodSingular hΓ = D.f ⁻¹' N.coordinateSingular := by
  ext x
  obtain ⟨j, hj, hg⟩ := D.germs x
  have he : V.chosenPeriodMap hΓ x = forget Γ (V.polarizedPeriodMap hΓ (M.point x)) :=
    (V.forget_polarizedPeriodMap hΓ (M.point x)).symm
  simp only [mem_preimage, periodSingular, he, (forget_injective Γ).mem_set_image, mem_setOf_eq,
    and_iff_right hg.1, N.mem_coordinateSingular_iff_not_regularAt hj]
  exact not_congr (exists_congr (hg.regular_iff hQ))

include D in
theorem closed : IsClosed (V.chosenPeriodMap hΓ ⁻¹' V.periodSingular hΓ) := by
  rw [D.preimage hQ]
  exact N.isClosed_coordinateSingular.preimage D.continuous

include D in
theorem proper : V.chosenPeriodMap hΓ ⁻¹' V.periodSingular hΓ ≠ univ := by
  rw [D.preimage hQ]
  intro he
  have hr : range D.f ⊆ N.coordinateSingular := by
    rintro _ ⟨x, rfl⟩
    change x ∈ D.f ⁻¹' N.coordinateSingular
    rw [he]
    exact mem_univ _
  exact N.closure_coordinateSingular_ne_univ (univ_subset_iff.mp (D.dense.closure_range ▸ closure_mono hr))

theorem conclusion (hs : M.Smooth) (ht : V.ClosedTransported)
    (hf : ∀ W ∈ V.comparisonLoci (D.f ⁻¹' N.coordinateSingular),
      Nonempty (ComparisonFamily V (W : Set X))) :
    V.ChosenConclusion hΓ (V.periodSingular hΓ) := by
  apply V.chosenConclusion_of_comparisonLoci hΓ hs ht (D.closed hQ) (D.proper hQ)
  rwa [D.preimage hQ]

end PeriodModel
end ZilberPink.Coordinates.Variation