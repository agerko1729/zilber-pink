import ZilberPink.HeckeDriveDense

/-!
# Extracting an open set of real parameters

Discard every family detected by a branch with a dense set
of admissible parameters. If infinitely many objects remain,
their sheets still approximate every real parameter of positive
determinant, contradicting Baire's theorem.
-/

namespace ZilberPink.Legendre.HeckeLift

open Set HeckeDrive
open scoped Topology
noncomputable section

theorem finite_of_detect {α ι : Type*} [Finite ι] {T : Set α} {E : α → ℕ → Prop} {D : α → ι → Param → Prop}
    {A : Set Param} (ho : IsOpen A) (hne : A.Nonempty) (hA : ∀ p ∈ A, 0 < p.1)
    (he : ∀ a ∈ T, ∃ n, E a n) (hf : ∀ n, {a ∈ T | E a n}.Finite)
    (hd : ∀ a ∈ T, ∀ n, E a n → ∀ p ∈ A, Rational p → OnSheet n p → ∃ i, D a i p)
    (hg : ∀ i, (∃ p ∈ A, p ∈ interior (closure {q ∈ A | ∃ a ∈ T, D a i q})) →
      {a ∈ T | ∃ p ∈ A, D a i p}.Finite) : T.Finite := by
  let H := fun i => {q ∈ A | ∃ a ∈ T, D a i q}
  let B := {i | ∃ p ∈ A, p ∈ interior (closure (H i))}
  let Q := ⋃ i ∈ B, {a ∈ T | ∃ p ∈ A, D a i p}
  have hQ : Q.Finite := (toFinite B).biUnion hg
  by_contra h
  let N := {n | ∃ a ∈ T \ Q, E a n}
  have hn : N.Infinite := by
    intro hN
    apply h
    refine (hQ.union (hN.biUnion (fun n _ => hf n))).subset ?_
    intro a ha
    by_cases ht : a ∈ Q
    · exact .inl ht
    obtain ⟨n,h₁⟩ := he _ ha
    exact .inr (mem_iUnion₂.mpr ⟨n,⟨a,⟨ha,ht⟩,h₁⟩,ha,h₁⟩)
  let C := ⋃ i : ↥(Bᶜ), closure (H i.val)
  have hc : IsClosed C := isClosed_iUnion_of_finite fun _ => isClosed_closure
  have hh : sheets N ∩ A ⊆ C := by
    rintro p ⟨⟨hr,n,⟨a,⟨ha,hq⟩,ha'⟩,_,hp⟩,ht⟩
    obtain ⟨i,hi⟩ := hd _ ha _ ha' p ht hr hp
    have hi' : i ∉ B := fun hb => hq (mem_iUnion₂.mpr ⟨i,hb,ha,p,ht,hi⟩)
    exact mem_iUnion.mpr ⟨⟨i,hi'⟩,subset_closure ⟨ht,a,ha,hi⟩⟩
  have ht : A ⊆ C := by
    intro p hp
    apply closure_minimal hh hc
    rw [mem_closure_iff_frequently]
    exact (mem_closure_iff_frequently.mp (dense hn (hA _ hp))).and_eventually (ho.mem_nhds hp)
  have hm : IsMeagre C := by
    apply isMeagre_iUnion
    intro i
    apply IsNowhereDense.isMeagre
    rw [IsNowhereDense,closure_closure]
    apply not_nonempty_iff_eq_empty.mp
    rintro ⟨p,hp⟩
    obtain ⟨t,ht,ht'⟩ := mem_closure_iff_nhds.mp (interior_subset hp) _ (isOpen_interior.mem_nhds hp)
    exact i.property ⟨t,ht'.1,ht⟩
  exact not_isMeagre_of_isOpen ho hne (hm.mono ht)

end
end ZilberPink.Legendre.HeckeLift
