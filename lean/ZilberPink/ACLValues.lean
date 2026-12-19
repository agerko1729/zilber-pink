import ZilberPink.ACLOmitted
import ZilberPink.ACLFlag
import ZilberPink.ACLPoints

/-!
# Counting period values on one curve

Use the curve for any set saturated in the chosen
quotient. Only finitely many values can be missed.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) {z : X} {Γ : Subgroup (RationalChange r)}
    (hΓ : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel hs z Γ)

include hl

theorem finite_missing_chosen (hp : V.data.p (whole X) ≤ 1) (A : M.SurjectiveCurve) :
    (range (V.chosenPeriodMap hΓ) \ range (V.chosenPeriodMap hΓ ∘ A.f)).Finite := by
  let F := V.chosenPeriodMap hΓ
  let P := V.hodgePeriodMap hΓ hs ∘ M.point
  have hi (b) : (F '' (P ⁻¹' {b})).Finite := by
    apply Set.Subsingleton.finite
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact (V.hodgePeriodMap_eq_iff hs hΓ x y).mp ((mem_singleton_iff.mp hx).trans (mem_singleton_iff.mp hy).symm)
  have ht := (V.finite_omitted_by_curve hs hΓ hl hp A).biUnion (fun b _ => hi b)
  apply ht.subset
  rintro _ ⟨⟨x,rfl⟩,hx⟩
  refine mem_iUnion₂.mpr ⟨P x,⟨?_,?_⟩,x,rfl,rfl⟩
  · rw [V.hodgePeriodImage_whole hs hΓ]
    exact subset_closure (mem_range_self x)
  rintro ⟨t,ht⟩
  exact hx ⟨t,(V.hodgePeriodMap_eq_iff hs hΓ (A.f t) x).mp ht⟩

theorem finite_chosen_of_curve (hp : V.data.p (whole X) ≤ 1) (A : M.SurjectiveCurve)
    {S : Set X} (hS : ∀ x ∈ S, ∀ y, V.chosenPeriodMap hΓ y = V.chosenPeriodMap hΓ x → y ∈ S)
    (h : (A.f ⁻¹' S).Finite) : (V.chosenPeriodMap hΓ '' S).Finite := by
  let F := V.chosenPeriodMap hΓ
  apply ((V.finite_missing_chosen hs hΓ hl hp A).union (h.image (F ∘ A.f))).subset
  rintro _ ⟨x,hx,rfl⟩
  by_cases he : F x ∈ range (F ∘ A.f)
  · obtain ⟨y,hy⟩ := he
    exact Or.inr ⟨y,hS x hx (A.f y) hy,hy⟩
  exact Or.inl ⟨mem_range_self x,he⟩

theorem finite_exceptional_periods_of_curve (hp : V.data.p (whole X) ≤ 1) (A : M.SurjectiveCurve)
    (h : (optima (V.pullback A.regular).data.e univ).Finite) :
    (V.chosenPeriodMap hΓ '' V.exceptionalPoints).Finite := by
  apply V.finite_chosen_of_curve hs hΓ hl hp A _ ((V.finite_exceptional_preimage_iff hs A hp).mpr h)
  intro x hx y he
  change V.pointOrbitRank y + 2 ≤ _
  rw [V.pointOrbitRank_eq_of_chosen hΓ he]
  exact hx

end ZilberPink.Coordinates.Variation
