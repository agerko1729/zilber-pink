import ZilberPink.EllipticFactorParameters

/-!
# Choosing a representative of each nonquadratic period class
-/

namespace ZilberPink.Legendre.Factors

open Set
noncomputable section

variable {I : Type} [Finite I] (u : I → ℂ)

theorem parameterClasses_le : (parameterClasses u).ncard ≤ Nat.card I :=
  (ncard_image_le (toFinite _)).trans (ncard_le_card _)

theorem exists_representatives :
    ∃ f : Fin (parameterClasses u).ncard → I, ∀ i, u i ∉ exceptional →
      ∃ j, PeriodMatch (u (f j)) (u i) := by
  classical
  let C := parameterClasses u
  letI : Fintype C := Fintype.ofFinite C
  have he : Fintype.card C = (parameterClasses u).ncard := by
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  let e : C ≃ Fin (parameterClasses u).ncard := (Fintype.equivFin C).trans (finCongr he)
  choose f _ hf using (show ∀ c : C, ∃ i, u i ∉ exceptional ∧
    {j | PeriodMatch (u i) (u j)} = c.val from fun c => c.property)
  refine ⟨f ∘ e.symm,fun i hi => ?_⟩
  let c : C := ⟨{j | PeriodMatch (u i) (u j)},⟨i,hi,rfl⟩⟩
  refine ⟨e c,?_⟩
  rw [Function.comp_apply,e.symm_apply_apply]
  exact (same_class_iff (periods u) _ _).mp (hf c)

theorem parameterClasses_mono {u v : I → ℂ}
    (h : ∀ i, v i ∉ exceptional → u i ∉ exceptional)
    (he : ∀ i j, v i ∉ exceptional → v j ∉ exceptional → PeriodMatch (u i) (u j) → PeriodMatch (v i) (v j)) :
    (parameterClasses v).ncard ≤ (parameterClasses u).ncard := by
  classical
  choose f hf hc using (show ∀ c : parameterClasses v, ∃ i, v i ∉ exceptional ∧
    {j | PeriodMatch (v i) (v j)} = c.val from fun c => c.property)
  let g : parameterClasses v → parameterClasses u := fun c =>
    ⟨{j | PeriodMatch (u (f c)) (u j)},⟨f c,h _ (hf c),rfl⟩⟩
  have hi : Function.Injective g := by
    intro b c hh
    apply Subtype.ext
    rw [← hc b,← hc c]
    exact (same_class_iff (periods v) _ _).mpr (he _ _ (hf b) (hf c)
      ((same_class_iff (periods u) _ _).mp (congrArg Subtype.val hh)))
  simpa only [Nat.card_coe_set_eq] using Nat.card_le_card_of_injective g hi

end
end ZilberPink.Legendre.Factors
