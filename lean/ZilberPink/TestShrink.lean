import ZilberPink.TestLineSamples

/-!
# Thinning a constructible family in one coordinate while respecting equal fibers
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
