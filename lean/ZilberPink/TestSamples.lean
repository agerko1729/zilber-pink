import ZilberPink.TestLineSamples
import Mathlib.Data.Fintype.Pi

/-!
# Finite samples of constructible fibers with uniformly bounded cardinality
-/

/-!
## Thinning a constructible family in one coordinate while respecting equal fibers
-/

namespace ZilberPink.AffineTest

open Function Set Filter
open scoped Topology
noncomputable section

open MvPolynomial

variable {I J : Type}

def narrow (j : J) (K : Finset ℂ) (A : Set (J → ℂ)) : Set (J → ℂ) :=
  {y ∈ A | y j ∈ K ∨ ¬ ∃ u ∈ A, u j ∈ K}

theorem narrow_nonempty {j : J} {K : Finset ℂ} {A : Set (J → ℂ)} (h : A.Nonempty) :
    (narrow j K A).Nonempty := by
  by_cases he : ∃ u ∈ A, u j ∈ K
  · obtain ⟨u,hu,hk⟩ := he
    exact ⟨u,hu,Or.inl hk⟩
  obtain ⟨u,hu⟩ := h
  exact ⟨u,hu,Or.inr he⟩

variable [Finite I] [Finite J] {S : Set (I ⊕ J → ℂ)} (h : Test S) (j : J)
include h

theorem Test.narrow_family (K : Finset ℂ) :
    ∃ T : Set (I ⊕ J → ℂ), Test T ∧ ∀ x, fiber T x = narrow j K (fiber S x) := by
  have hk : Test {v : I ⊕ J → ℂ | v (Sum.inr j) ∈ K} := by
    convert Test.exists' (fun t : K => Test.eq (Expression.proj (Sum.inr j : I ⊕ J))
      (Expression.const t.1)) using 1
    ext v
    exact ⟨fun hv => ⟨⟨_,hv⟩,rfl⟩,fun ⟨t,he⟩ => show v (Sum.inr j) ∈ K from he.symm ▸ t.2⟩
  have hh := (h.inter hk).project (Sum.inl : I → I ⊕ J)
  refine ⟨_,h.inter (hk.union (hh.compl.preimage (fun i => Expression.proj (Sum.inl i : I ⊕ J)))),?_⟩
  intro x
  ext y
  refine and_congr_right fun _ => or_congr Iff.rfl (not_congr ?_)
  constructor
  · rintro ⟨v,⟨hv,hw⟩,he⟩
    change v ∘ Sum.inl = x at he
    have he' : Sum.elim x (v ∘ Sum.inr) = v := by rw [← he];funext a;cases a <;> rfl
    exact ⟨v ∘ Sum.inr,by change Sum.elim _ _ ∈ S;rwa [he'],hw⟩
  rintro ⟨u,hu,hv⟩
  exact ⟨Sum.elim x u,⟨hu,hv⟩,rfl⟩
end
end ZilberPink.AffineTest

/-!
## Uniform cardinality in a selected coordinate of a constructible family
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

/-!
## Uniform and coherent finite selection over constructible fibers
-/

namespace ZilberPink.AffineTest

open Function Set Filter
open scoped Topology
noncomputable section

open MvPolynomial

variable {I J : Type}

variable [Finite I] [Finite J] {S : Set (I ⊕ J → ℂ)}

structure Thins (T S : Set (I ⊕ J → ℂ)) : Prop where
  test : Test T
  subset : ∀ x, fiber T x ⊆ fiber S x
  inhabited : ∀ x, (fiber S x).Nonempty → (fiber T x).Nonempty
  equal : ∀ x y, fiber S x = fiber S y → fiber T x = fiber T y

theorem Test.axes (h : Test S) (H : Finset J) :
    ∃ T : Set (I ⊕ J → ℂ), Thins T S ∧ ∃ b : ℕ,
      ∀ x j, j ∈ H → ∃ E : Finset ℂ, E.card ≤ b ∧ ∀ y ∈ fiber T x, y j ∈ E := by
  classical
  induction H using Finset.induction_on with
  | empty =>
    exact ⟨S,⟨h,fun _ => Subset.rfl,fun _ h => h,fun _ _ h => h⟩,0,by simp⟩
  | @insert j H _ ih =>
    obtain ⟨T,hT,b,hb⟩ := ih
    obtain ⟨K,hK⟩ := hT.test.axis j
    obtain ⟨U,hU,he⟩ := hT.test.narrow_family j K
    have hu (x) : fiber U x ⊆ fiber T x := by rw [he];exact fun _ hw => hw.1
    refine ⟨U,⟨hU,fun x => (hu x).trans (hT.subset x),?_,?_⟩,max b K.card,?_⟩
    · intro x hx
      rw [he]
      exact narrow_nonempty (hT.inhabited x hx)
    · intro x y h'
      rw [he,he,hT.equal x y h']
    intro x k hk
    rcases Finset.mem_insert.mp hk with h' | h'
    · subst k
      rw [he]
      obtain ⟨E,hE,hc⟩ := hK x
      exact ⟨E,hE.trans (le_max_right _ _),hc⟩
    obtain ⟨E,hE,hc⟩ := hb x k h'
    exact ⟨E,hE.trans (le_max_left _ _),fun y hy => hc y (hu x hy)⟩
end
end ZilberPink.AffineTest

/-! ## Sampling the constructible fibers -/

namespace ZilberPink.AffineTest

open Function Set Filter
open scoped Topology
noncomputable section

open MvPolynomial

variable {I J : Type}

variable [Finite I] [Fintype J] {S : Set (I ⊕ J → ℂ)}

/-- The samples agree on equal fibers, remain nonempty on all
nonempty fibers, and retain a constructible membership test. -/
theorem Test.samples (h : Test S) :
    ∃ T : Set (I ⊕ J → ℂ), Thins T S ∧ ∃ b : ℕ, ∀ x,
      ∃ E : Finset (J → ℂ), E.card ≤ b ∧ fiber T x = ↑E := by
  classical
  obtain ⟨T,hT,b,hb⟩ := h.axes Finset.univ
  refine ⟨T,hT,∏ _ : J, b,fun x => ?_⟩
  choose E hE he using fun j => hb x j (Finset.mem_univ _)
  let F := Fintype.piFinset E
  have hf : fiber T x ⊆ ↑F := fun y hy => Fintype.mem_piFinset.mpr fun j => he j y hy
  have hc : F.card ≤ ∏ _ : J, b := by
    rw [show F = Fintype.piFinset E from rfl,Fintype.card_piFinset]
    exact Finset.prod_le_prod' fun j _ => hE j
  refine ⟨F.filter (· ∈ fiber T x),(Finset.card_filter_le _ _).trans hc,?_⟩
  ext y
  exact ⟨fun h => Finset.mem_filter.mpr ⟨hf h,h⟩,fun h => (Finset.mem_filter.mp h).2⟩
end
end ZilberPink.AffineTest
