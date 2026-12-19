import ZilberPink.CMParameterIndex
import ZilberPink.CMDominantGrowth

/-!
# A discriminant bound from a polynomial estimate on each conjugacy orbit
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

/-- Use the union of the coordinate orbits of any finite tuple.
Only one value attaining the largest index needs to be conjugated
to the principal value. -/
theorem orbit_index_bound (C : ℝ) (hC : 0 ≤ C) (k : ℕ) :
    ∃ B : ℕ, ∀ S : Set ℂ, S.Finite → S ⊆ exceptional →
      (∀ (σ : ℂ ≃+* ℂ) x, x ∈ S → σ x ∈ S) →
      (∀ x ∈ S, ∃ y ∈ S, ‖jInvariant x‖ ≤ C * (discIndex y : ℝ)^k) →
      ∀ x ∈ S, discIndex x ≤ B := by
  classical
  obtain ⟨B,hB⟩ := eventually_atTop.mp (Delta.principal_large 768 C k)
  refine ⟨B,fun S hf hE hσ hu x hx => ?_⟩
  obtain ⟨z,hz,hm⟩ := hf.toFinset.exists_max_image discIndex ⟨x,hf.mem_toFinset.mpr hx⟩
  have he := hf.mem_toFinset.mp hz
  have hmax (y : ℂ) (hy : y ∈ S) := hm y (hf.mem_toFinset.mpr hy)
  apply (hmax x hx).trans
  by_contra! hd
  obtain ⟨σ,ht⟩ := conjugate_dominant (hE he)
  obtain ⟨y,hy,hq⟩ := hu (σ z) (hσ σ z he)
  rw [ht] at hq
  exact (hB _ hd.le).not_ge (hq.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (hmax y hy)) k) hC))

/-- The comparison is required at each joint conjugate. The two
coordinates can have different discriminants. -/
theorem finite_of_conjugate_bounds (S : Set (ℂ × ℂ)) (hE : S ⊆ exceptional ×ˢ exceptional)
    (C : ℝ) (hC : 0 ≤ C) (k : ℕ)
    (h : ∀ u ∈ S, ∀ σ : ℂ ≃+* ℂ,
      ‖jInvariant (σ u.1)‖ ≤ C * (discIndex (σ u.2) : ℝ)^k ∧
      ‖jInvariant (σ u.2)‖ ≤ C * (discIndex (σ u.1) : ℝ)^k) : S.Finite := by
  obtain ⟨B,hB⟩ := orbit_index_bound C hC k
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
    rintro _ (⟨σ,rfl⟩ | ⟨σ,rfl⟩)
    · exact ⟨σ y,Or.inr ⟨σ,rfl⟩,(h _ hu σ).1⟩
    exact ⟨σ x,Or.inl ⟨σ,rfl⟩,(h _ hu σ).2⟩
  exact ⟨⟨hx,he x (Or.inl ⟨RingEquiv.refl _,rfl⟩)⟩,hy,he y (Or.inr ⟨RingEquiv.refl _,rfl⟩)⟩
end
end ZilberPink.Legendre
