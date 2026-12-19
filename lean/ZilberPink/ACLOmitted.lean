import ZilberPink.ACLAnalytic
import ZilberPink.ACKOmitted

/-!
# Finitely many missing periods in period dimension at most one
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) {z : X} {Γ : Subgroup (RationalChange r)}
    (hΓ : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel hs z Γ)

theorem hodgePeriodImage_whole : V.domainPeriodImage hΓ (V.hodgeDomain z) (whole X) =
    range (V.hodgePeriodMap hΓ hs ∘ M.point) := by
  rw [V.hodgePeriodImage_eq hΓ hs]
  ext b
  exact ⟨fun ⟨x,_,he⟩ => ⟨M.value x,he⟩,fun ⟨x,he⟩ => ⟨M.point x,mem_univ _,he⟩⟩

include hl

theorem finite_omitted_by_curve (hp : V.data.p (whole X) ≤ 1) (A : M.SurjectiveCurve) :
    (closure (V.domainPeriodImage hΓ (V.hodgeDomain z) (whole X)) \
      range (V.hodgePeriodMap hΓ hs ∘ M.point ∘ A.f)).Finite := by
  rw [V.closure_eq_surjectiveCurve hs hΓ hl hp A]
  exact V.finite_curve_omitted hs hΓ hl A.proj A.regular

theorem finite_omitted_of_period_le_one (hp : V.data.p (whole X) ≤ 1) :
    let S := V.domainPeriodImage hΓ (V.hodgeDomain z) (whole X)
    (closure S \ S).Finite := by
  obtain ⟨A⟩ := M.exists_surjective_curve hs
  refine (V.finite_omitted_by_curve hs hΓ hl hp A).subset fun b hb => ⟨hb.1,?_⟩
  rintro ⟨x,rfl⟩
  apply hb.2
  rw [V.hodgePeriodImage_whole hs hΓ]
  exact mem_range_self (A.f x)

theorem singular_proper_of_period_le_one (hp : V.data.p (whole X) ≤ 1) :
    V.chosenPeriodMap hΓ ⁻¹' V.hodgeSingular hΓ ≠ univ :=
  V.domainSingular_preimage_ne_univ_of_analytic hs hΓ hl (V.analyticPeriodClosure_of_period_le_one hs hΓ hl hp).1

end ZilberPink.Coordinates.Variation
