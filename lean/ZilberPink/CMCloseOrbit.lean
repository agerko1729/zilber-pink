import ZilberPink.CMCloseValues

/-!
# Finiteness from proximity at every joint conjugate
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

theorem finite_of_close_conjugates (S : Set (ℂ × ℂ)) (hE : S ⊆ exceptional ×ˢ exceptional)
    (C : ℝ) (hC : 0 ≤ C) (k : ℕ)
    (h : ∀ u ∈ S, ∀ σ : ℂ ≃+* ℂ,
      ∀ m, discIndex (σ u.1) ≤ m → discIndex (σ u.2) ≤ m → CloseValues C k m (σ u.1) (σ u.2)) : S.Finite := by
  obtain ⟨B,hB⟩ := close_index_bound C hC k
  apply ((finite_discIndex B).prod (finite_discIndex B)).subset
  rintro ⟨x,y⟩ hu
  obtain ⟨hx,hy⟩ := hE hu
  let X := range fun σ : ℂ ≃+* ℂ => σ x
  let Y := range fun σ : ℂ ≃+* ℂ => σ y
  have hf := (finite_conjugates (exceptional_algebraic hx)).union (finite_conjugates (exceptional_algebraic hy))
  have he : ∀ z ∈ X ∪ Y, discIndex z ≤ B := by
    refine hB (X ∪ Y) hf ?_ ?_ ?_
    · rintro _ (⟨σ,rfl⟩ | ⟨σ,rfl⟩)
      · exact exceptional_stable hx σ
      exact exceptional_stable hy σ
    · rintro τ _ (⟨σ,rfl⟩ | ⟨σ,rfl⟩)
      · exact Or.inl ⟨σ.trans τ,rfl⟩
      exact Or.inr ⟨σ.trans τ,rfl⟩
    intro m hm
    have hh (σ : ℂ ≃+* ℂ) := h _ hu σ m (hm _ (Or.inl ⟨σ,rfl⟩)) (hm _ (Or.inr ⟨σ,rfl⟩))
    rintro _ (⟨σ,rfl⟩ | ⟨σ,rfl⟩)
    · exact ⟨σ y,Or.inr ⟨σ,rfl⟩,hh σ⟩
    exact ⟨σ x,Or.inl ⟨σ,rfl⟩,(hh σ).symm⟩
  exact ⟨⟨hx,he x (Or.inl ⟨RingEquiv.refl _,rfl⟩)⟩,hy,he y (Or.inr ⟨RingEquiv.refl _,rfl⟩)⟩
end
end ZilberPink.Legendre
