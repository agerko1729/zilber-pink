import ZilberPink.ACPFiber

/-!
# Two curve tests for the conjecture in period dimension one

Closedness of individual period fibers is a theorem here.
The two remaining counts concern points on one curve.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) {z : X} {Γ : Subgroup (RationalChange r)}
    (hΓ : V.monodromyGroup z ≤ Γ)
    (hl : V.DomainLevel hs z Γ)

include hs hl

variable (hp : V.data.p (whole X) = 1)
include hp

theorem finite_union_iff_points_one :
    FiniteUnion (V.chosenCombined hΓ (V.hodgeSingular hΓ)) ↔
      (V.chosenPeriodMap hΓ '' V.combinedPoints hΓ (V.hodgeSingular hΓ)).Finite := by
  rw [V.finite_union_iff_values_one hs hΓ hp (V.singular_proper_of_period_le_one hs hΓ hl hp.le)]
  exact and_iff_left (fun x _ => V.isClosed_domain_fiber_one hs hΓ hl hp.le _)

theorem finite_union_iff_two_tests_one (A : M.SurjectiveCurve) :
    FiniteUnion (V.chosenCombined hΓ (V.hodgeSingular hΓ)) ↔
      (optima (V.pullback A.regular).data.e univ).Finite ∧
      (A.f ⁻¹' (V.groupDrop ∩ V.chosenPeriodMap hΓ ⁻¹' V.hodgeSingular hΓ)).Finite := by
  rw [V.finite_union_iff_curve_one hs hΓ hl hp A,← and_assoc]
  exact and_iff_left (fun x _ => V.isClosed_domain_fiber_one hs hΓ hl hp.le _)

theorem finite_numerical_iff_curve_one (A : M.SurjectiveCurve) :
    FiniteLocus (V.chosenImageNumerical hΓ) ↔ (optima (V.pullback A.regular).data.e univ).Finite :=
  (V.finite_numerical_iff_exceptional_periods hΓ hs hp
    (fun _ _ => V.isClosed_domain_fiber_one hs hΓ hl hp.le _)).trans
    (V.finite_exceptional_periods_iff_curve hs hΓ hl hp A)

theorem finite_union_iff_optima_of_closed_singular_one (A : M.SurjectiveCurve)
    (hc : IsClosed (V.chosenPeriodMap hΓ ⁻¹' V.hodgeSingular hΓ)) :
    FiniteUnion (V.chosenCombined hΓ (V.hodgeSingular hΓ)) ↔
      (optima (V.pullback A.regular).data.e univ).Finite :=
  (V.finite_union_iff_conclusion_one hs hΓ hp (V.singular_proper_of_period_le_one hs hΓ hl hp.le)).trans
    (V.conclusion_iff_curve_optima_one hs hΓ hl hp A hc (fun _ _ => V.isClosed_domain_fiber_one hs hΓ hl hp.le _))

end ZilberPink.Coordinates.Variation
