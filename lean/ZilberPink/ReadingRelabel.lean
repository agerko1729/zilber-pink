import ZilberPink.ReadingBlock

/-!
# Balanced readings under changes of coordinates and product projection
-/

namespace ZilberPink.Entropy

open Function Set Filter
open scoped Topology
noncomputable section


variable {Ω E Y Z : Type} [Fintype Ω] {e : Ω → E}

theorem Balanced.pull (h : Balanced e) (f : Ω ≃ Ω) : Balanced (e ∘ f) := by
  intro x y
  rw [mass_equiv,mass_equiv,h x y]

theorem Balanced.relabel (h : Balanced e) (f : E ≃ Y) : Balanced (f ∘ e) := by
  classical
  have he (x : E) : mass (f ∘ e) (f x) = mass e x := by
    rw [mass_eq_sum,mass_eq_sum]
    simp only [Function.comp_apply, f.injective.eq_iff]
  intro x y
  obtain ⟨u,rfl⟩ := f.surjective x
  obtain ⟨v,rfl⟩ := f.surjective y
  rw [he,he,h u v]

theorem Balanced.fst [Fintype Y] [Fintype Z] [Nonempty Y] [Nonempty Z] {u : Ω → Y × Z}
    (h : Balanced u) : Balanced (Prod.fst ∘ u) := by
  classical
  obtain ⟨A,hA,L,hL⟩ := h.frame
  letI := hA
  have he (x : A × (Y × Z)) : u (L x) = x.2 := by simp [← hL]
  have hs (s : Y) : mass (Prod.fst ∘ u) s = (Fintype.card A : ℝ) * Fintype.card Z := by
    rw [← mass_equiv L, mass_eq_sum]
    simp only [Function.comp_apply,he,Fintype.sum_prod_type]
    have hh (y : Y) : (∑ _ : Z, if y = s then (1:ℝ) else 0) =
        if y = s then (Fintype.card Z : ℝ) else 0 := by split <;> simp_all
    simp only [hh]
    simp
  intro x y
  rw [hs,hs]

end
end ZilberPink.Entropy
