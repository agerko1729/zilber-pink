import ZilberPink.TestLineDegree

/-!
# Sampling nonempty constructible subsets of a line uniformly in a family
-/

namespace ZilberPink.AffineTest

open Function Set Filter
open scoped Topology
noncomputable section

open MvPolynomial

variable {I J : Type}

variable {S : Set (I ⊕ Unit → ℂ)}

/-- Either the fiber meets a fixed finite grid, or its entire
cardinality is bounded by the grid size. -/
theorem Test.line_samples (h : Test S) :
    ∃ K : Finset ℂ, ∀ x : I → ℂ, (∀ t ∈ K, Sum.elim x (fun _ => t) ∉ S) →
      ∃ E : Finset ℂ, E.card ≤ K.card ∧ ∀ u, Sum.elim x (fun _ => u) ∈ S → u ∈ E := by
  classical
  obtain ⟨F,hF⟩ := h.basic
  let P := F.biUnion (fun C => insert C.f (Finset.univ.image C.g))
  obtain ⟨d,hd⟩ := line_zeros P
  let K := (Finset.range (d+1)).image (fun n : ℕ => (n : ℂ))
  have hc : K.card = d+1 := (Finset.card_image_of_injective _ Nat.cast_injective).trans (Finset.card_range _)
  refine ⟨K,fun x hx => ?_⟩
  obtain ⟨E,hE,he⟩ := hd x
  have hn : ¬ K ⊆ E := fun hh => by have := Finset.card_le_card hh; omega
  obtain ⟨t,ht,ht'⟩ := Finset.not_subset.mp hn
  refine ⟨E,by omega,fun u hu => ?_⟩
  by_contra hm
  obtain ⟨C,hC,hg,hf⟩ := (hF _).mp hu
  have hf' : C.f ∈ P := Finset.mem_biUnion.mpr ⟨C,hC,Finset.mem_insert_self _ _⟩
  have hg' (i) : C.g i ∈ P := Finset.mem_biUnion.mpr ⟨C,hC,Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩
  exact hx _ ht ((hF _).mpr ⟨C,hC,fun i => (he _ (hg' i) _ hm _ ht').mp (hg i),
    fun h' => hf ((he _ hf' _ hm _ ht').mpr h')⟩)
end
end ZilberPink.AffineTest
