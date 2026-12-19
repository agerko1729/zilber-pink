import ZilberPink.EllipticFactorClasses

/-!
# Counting independent elliptic parameters in the presence of fixed factors
-/

namespace ZilberPink.Legendre.Factors

open Set Function
noncomputable section

variable {I : Type} [Finite I] {n : ℕ} {u v : I → ℂ}

theorem count_more_classes (a : Fin n → I) (b : I → I)
    (ha : ∀ i, u (a i) ∉ exceptional) (hb : ∀ i, u (b i) = v i)
    (hi : ∀ i j, PeriodMatch (u (a i)) (u (a j)) → i = j)
    (hd : ∀ i j, ¬ PeriodMatch (u (a i)) (u (b j))) :
    n + (parameterClasses v).ncard ≤ (parameterClasses u).ncard := by
  classical
  choose f hf hc using (show ∀ c : parameterClasses v, ∃ i, v i ∉ exceptional ∧
    {j | PeriodMatch (v i) (v j)} = c.val from fun c => c.property)
  let F : Fin n → parameterClasses u := fun i =>
    ⟨{j | PeriodMatch (u (a i)) (u j)},⟨a i,ha i,rfl⟩⟩
  let G : parameterClasses v → parameterClasses u := fun c =>
    ⟨{j | PeriodMatch (u (b (f c))) (u j)},⟨b (f c),by simpa only [mem_setOf_eq,hb] using hf c,rfl⟩⟩
  have hh (i c) : F i ≠ G c := fun h =>
    hd i (f c) ((same_class_iff (periods u) _ _).mp (congrArg Subtype.val h))
  have hinj : Injective (Sum.elim F G) := by
    rintro (i | c) (j | d) h
    · exact congrArg Sum.inl (hi i j ((same_class_iff (periods u) _ _).mp (congrArg Subtype.val h)))
    · exact (hh _ _ h).elim
    · exact (hh _ _ h.symm).elim
    have he : PeriodMatch (u (b (f c))) (u (b (f d))) :=
      (same_class_iff (periods u) _ _).mp (congrArg Subtype.val h)
    rw [hb,hb] at he
    apply congrArg Sum.inr
    apply Subtype.ext
    rw [← hc c,← hc d]
    exact (same_class_iff (periods v) _ _).mpr he
  simpa only [Nat.card_sum,Nat.card_fin,Nat.card_coe_set_eq] using Nat.card_le_card_of_injective _ hinj

end
end ZilberPink.Legendre.Factors
