import ZilberPink.AndreParametersPattern

/-!
# Two losses of independent elliptic coordinates

A decrease by at least two in the number of non-CM classes has
a witness involving three or four formerly independent slots.
The four-slot case uses two disjoint correspondence pairs.
-/

namespace ZilberPink.Legendre.DisjointCusp

open Factors Set Coordinates
noncomputable section
variable {I K : Type} {u : I → ℂ}

def Free (u : I → ℂ) : Prop :=
  (∀ i, u i ∉ exceptional) ∧ (∀ i j, i ≠ j → ¬ PeriodMatch (u i) (u j))

theorem Free.restrict (h : Free u) {e : K → I} (he : Function.Injective e) : Free (u ∘ e) :=
  ⟨fun _ => h.1 _,fun _ _ hij => h.2 _ _ (he.ne hij)⟩

theorem Free.rank [Finite I] (h : Free u) : (parameterClasses u).ncard = Nat.card I := by
  let f := fun i : I => {j | PeriodMatch (u i) (u j)}
  have hi : Function.Injective f := by
    intro i j he
    by_contra hn
    exact h.2 i j hn ((same_class_iff (periods u) i j).mp he)
  rw [parameterClasses,show {i | u i ∉ exceptional} = univ from eq_univ_of_forall h.1,
    ncard_image_of_injective _ hi,ncard_univ]

def Low (u : Fin 3 → ℂ) : Prop :=
  (u 0 ∈ exceptional ∨ PeriodMatch (u 0) (u 2)) ∧ (u 1 ∈ exceptional ∨ PeriodMatch (u 1) (u 2))

theorem Low.rank {u : Fin 3 → ℂ} (h : Low u) : (parameterClasses u).ncard ≤ 1 := by
  let c := {j | PeriodMatch (u 2) (u j)}
  have he : parameterClasses u ⊆ {c} := by
    rintro _ ⟨i,hi,rfl⟩
    fin_cases i
    · exact (same_class_iff (periods u) 0 2).mpr (h.1.resolve_left hi)
    · exact (same_class_iff (periods u) 1 2).mpr (h.2.resolve_left hi)
    rfl
  exact (ncard_le_ncard he).trans_eq (ncard_singleton c)

def TwoPairs (u : Fin 4 → ℂ) : Prop := PeriodMatch (u 0) (u 1) ∧ PeriodMatch (u 2) (u 3)

def Witness (u v : I → ℂ) : Prop :=
  (∃ e : Fin 3 → I, Free (u ∘ e) ∧ Low (v ∘ e)) ∨
  (∃ e : Fin 4 → I, Free (u ∘ e) ∧ TwoPairs (v ∘ e))

private theorem injective_three {a b c : I} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Function.Injective ![a,b,c] := by
  intro i j h
  have h' := h.symm
  fin_cases i <;> fin_cases j <;> first | rfl | contradiction

private theorem injective_four {a b c d : I} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : Function.Injective ![a,b,c,d] := by
  intro i j h
  have h' := h.symm
  fin_cases i <;> fin_cases j <;> first | rfl | contradiction

private theorem witness_of_missing [Finite I] {v : I → ℂ} (h : Free u) (hc : 3 ≤ Nat.card I)
    {T : Set I} (ht : T.ncard + 2 ≤ Nat.card I)
    (hr : ∀ i, v i ∈ exceptional ∨ ∃ j ∈ T, PeriodMatch (v i) (v j)) : Witness u v := by
  classical
  have hn : ¬ Tᶜ.ncard ≤ 1 := by rw [ncard_compl]; omega
  rw [ncard_le_one (toFinite _)] at hn
  push Not at hn
  obtain ⟨i,hi,j,hj,hij⟩ := hn
  have htri (b : I) (hb : i ≠ b) (hb' : j ≠ b)
      (h₁ : v i ∈ exceptional ∨ PeriodMatch (v i) (v b))
      (h₂ : v j ∈ exceptional ∨ PeriodMatch (v j) (v b)) : Witness u v :=
    Or.inl ⟨![i,j,b],h.restrict (injective_three hij hb hb'),h₁,h₂⟩
  have ha (b : I) (hb : b ∈ T) : i ≠ b ∧ j ≠ b :=
    ⟨fun e => hi (e.symm ▸ hb),fun e => hj (e.symm ▸ hb)⟩
  rcases hr i with h₁ | ⟨a,h₁,hA⟩ <;> rcases hr j with h₂ | ⟨b,h₂,hB⟩
  · have hh : ¬ univ ⊆ ({i,j} : Set I) := by
      intro he
      have hu := ncard_le_ncard he
      rw [ncard_univ,ncard_pair hij] at hu
      omega
    obtain ⟨b,_,hb⟩ := not_subset.mp hh
    exact htri b (fun he => hb (Or.inl he.symm)) (fun he => hb (Or.inr he.symm)) (Or.inl h₁) (Or.inl h₂)
  · exact htri b (ha b h₂).1 (ha b h₂).2 (Or.inl h₁) (Or.inr hB)
  · exact htri a (ha a h₁).1 (ha a h₁).2 (Or.inr hA) (Or.inl h₂)
  by_cases he : a = b
  · exact htri b (ha b h₂).1 (ha b h₂).2 (Or.inr (he ▸ hA)) (Or.inr hB)
  exact Or.inr ⟨![i,a,j,b],h.restrict (injective_four (ha a h₁).1 hij (ha b h₂).1
    (ha a h₁).2.symm he (ha b h₂).2),hA,hB⟩

theorem exists_witness [Finite I] {v : I → ℂ} (hc : 3 ≤ (parameterClasses u).ncard)
    (hd : (parameterClasses v).ncard + 2 ≤ (parameterClasses u).ncard) : Witness u v := by
  classical
  let C := parameterClasses u
  choose f hf he using (show ∀ t : C, ∃ i, u i ∉ exceptional ∧
    {j | PeriodMatch (u i) (u j)} = t.val from fun t => t.property)
  have hu : Free (u ∘ f) := ⟨hf,fun i j hij hm => hij (Subtype.ext
    ((he i).symm.trans (((same_class_iff (periods u) _ _).mpr hm).trans (he j))))⟩
  let F (i : C) := {j | PeriodMatch (v (f i)) (v j)}
  let D := F '' {i | v (f i) ∉ exceptional}
  choose g _ hg using (show ∀ d : D, ∃ i, v (f i) ∉ exceptional ∧ F i = d.val from fun d => d.property)
  have he : D ⊆ parameterClasses v := by rintro _ ⟨i,hi,rfl⟩; exact ⟨f i,hi,rfl⟩
  have hl : (range g).ncard ≤ (parameterClasses v).ncard := by
    rw [← image_univ]
    exact (ncard_image_le (toFinite _)).trans (by rw [ncard_univ,Nat.card_coe_set_eq]; exact ncard_le_ncard he)
  have hr (i : C) : v (f i) ∈ exceptional ∨ ∃ j ∈ range g, PeriodMatch (v (f i)) (v (f j)) := by
    by_cases hi : v (f i) ∈ exceptional
    · exact Or.inl hi
    let d : D := ⟨F i,⟨i,hi,rfl⟩⟩
    exact Or.inr ⟨g d,mem_range_self _,(same_class_iff (periods v) _ _).mp (hg d).symm⟩
  have hn : Nat.card C = (parameterClasses u).ncard := Nat.card_coe_set_eq _
  rcases witness_of_missing (v:=v ∘ f) hu (hn.symm ▸ hc) (T:=range g) (by omega) hr with ⟨e,h,k⟩ | ⟨e,h,k⟩
  · exact Or.inl ⟨f ∘ e,h,k⟩
  exact Or.inr ⟨f ∘ e,h,k⟩

end
end ZilberPink.Legendre.DisjointCusp
