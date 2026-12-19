import ZilberPink.TestAxis

/-!
# Uniform and coherent finite selection over constructible fibers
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
