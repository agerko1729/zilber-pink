import ZilberPink.ACLTest
import ZilberPink.ACLFiber

/-!
# The finite-union problem at period dimension one

The test on the curve uses the singularities of the entire
image closure at the original level. In particular changing
the level on the curve is unnecessary.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) {z : X} {Γ : Subgroup (RationalChange r)}
    (hΓ : V.monodromyGroup z ≤ Γ)
    (hl : V.DomainLevel hs z Γ) (hp : V.data.p (whole X) = 1)
    (A : M.SurjectiveCurve)

include hs hl hp

theorem finite_union_iff_curve_one :
    FiniteUnion (V.chosenCombined hΓ (V.hodgeSingular hΓ)) ↔
      (optima (V.pullback A.regular).data.e univ).Finite ∧
      (A.f ⁻¹' (V.groupDrop ∩ V.chosenPeriodMap hΓ ⁻¹' V.hodgeSingular hΓ)).Finite ∧
      ∀ x ∈ V.combinedPoints hΓ (V.hodgeSingular hΓ),
        IsClosed (V.chosenPeriodMap hΓ ⁻¹' {V.chosenPeriodMap hΓ x}) := by
  let S := V.combinedPoints hΓ (V.hodgeSingular hΓ)
  have he : (V.chosenPeriodMap hΓ '' S).Finite ↔ (A.f ⁻¹' S).Finite :=
    ⟨V.finite_curve_of_chosen hs hΓ hl hp A,V.finite_chosen_of_curve hs hΓ hl hp.le A
      (fun _ hx _ hh => V.combinedPoints_of_chosen hΓ hx hh)⟩
  rw [V.finite_union_iff_values_one hs hΓ hp (V.singular_proper_of_period_le_one hs hΓ hl hp.le),he]
  simp only [S,combinedPoints,preimage_union,finite_union,V.finite_exceptional_preimage_iff hs A hp.le,and_assoc]

theorem conclusion_iff_curve_optima_one
    (hc : IsClosed (V.chosenPeriodMap hΓ ⁻¹' V.hodgeSingular hΓ))
    (hf : ∀ x ∈ V.exceptionalPoints, IsClosed (V.chosenPeriodMap hΓ ⁻¹' {V.chosenPeriodMap hΓ x})) :
    V.ChosenConclusion hΓ (V.hodgeSingular hΓ) ↔ (optima (V.pullback A.regular).data.e univ).Finite :=
  (V.chosenConclusion_iff_numerical_of_period_le_one hΓ hs hp.le hc
    (V.singular_proper_of_period_le_one hs hΓ hl hp.le)).trans
    ((V.finite_numerical_iff_exceptional_periods hΓ hs hp hf).trans
      (V.finite_exceptional_periods_iff_curve hs hΓ hl hp A))

theorem finite_union_iff_curve_compact_one (hk : M.ClassicallyCompact) :
    FiniteUnion (V.chosenCombined hΓ (V.hodgeSingular hΓ)) ↔
      (optima (V.pullback A.regular).data.e univ).Finite :=
  (V.finite_union_iff_conclusion_one hs hΓ hp (V.singular_proper_of_period_le_one hs hΓ hl hp.le)).trans
    ((V.domainConclusion_iff_exceptional_periods_compact hs hΓ hl hk hp).trans
      (V.finite_exceptional_periods_iff_curve hs hΓ hl hp A))

end ZilberPink.Coordinates.Variation
