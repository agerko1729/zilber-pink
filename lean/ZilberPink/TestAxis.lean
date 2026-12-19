import ZilberPink.TestShrink

/-!
# Uniform cardinality in a selected coordinate of a constructible family
-/

namespace ZilberPink.AffineTest

open Function Set Filter
open scoped Topology
noncomputable section

open MvPolynomial

variable {I J : Type}

variable [Finite I] [Finite J] {S : Set (I ⊕ J → ℂ)}

theorem Test.axis (h : Test S) (j : J) : ∃ K : Finset ℂ, ∀ x : I → ℂ,
    ∃ E : Finset ℂ, E.card ≤ K.card ∧ ∀ y ∈ narrow j K (fiber S x), y j ∈ E := by
  let a : I ⊕ Unit → I ⊕ J := Sum.elim Sum.inl (fun _ => Sum.inr j)
  let P := (fun z => z ∘ a) '' S
  obtain ⟨K,hK⟩ := (h.project a).line_samples
  refine ⟨K,fun x => ?_⟩
  have he (t : ℂ) : Sum.elim x (fun _ => t) ∈ P ↔ ∃ y ∈ fiber S x, y j = t := by
    constructor
    · rintro ⟨u,hu,h₁⟩
      have h₂ : Sum.elim x (u ∘ Sum.inr) = u := by
        funext i
        cases i with
        | inl i => exact (congrFun h₁ (Sum.inl i)).symm
        | inr i => rfl
      exact ⟨u ∘ Sum.inr,by change Sum.elim _ _ ∈ S;rwa [h₂],congrFun h₁ (Sum.inr ())⟩
    rintro ⟨y,hy,rfl⟩
    refine ⟨Sum.elim x y,hy,funext fun i => ?_⟩
    cases i <;> rfl
  by_cases h₁ : ∃ y ∈ fiber S x, y j ∈ K
  · exact ⟨K,le_rfl,fun _ hy => hy.2.resolve_right (not_not_intro h₁)⟩
  obtain ⟨E,hE,hu⟩ := hK x (by
    intro t ht hv
    obtain ⟨y,hy,rfl⟩ := (he t).mp hv
    exact h₁ ⟨y,hy,ht⟩)
  exact ⟨E,hE,fun y hy => hu _ ((he _).mpr ⟨y,hy.1,rfl⟩)⟩
end
end ZilberPink.AffineTest
