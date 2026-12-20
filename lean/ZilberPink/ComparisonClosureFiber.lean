import ZilberPink.HeckeDegreeUniform
import ZilberPink.ArithmeticSpreadDimension

/-!
# Closed constraints above a generic coefficient parameter

An arithmetic component above the arithmetic closure of a
parameter satisfies an arithmetic closed constraint if its
nonempty fiber at that parameter satisfies the constraint.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T] [IrreducibleSpace X]
    {n m : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m} {f : X → T}

theorem StableOverAlgebraics.subset_of_arithmetic_fiber (hm : M.StableOverAlgebraics)
    (hn : N.StableOverAlgebraics) (hf : Continuous f) (he : ∀ σ x, f (hm.act σ x) = hn.act σ (f x))
    {Z : Subvariety X} (hz : Chow.DefinedOverAlgebraics M.chow (Z : Set X))
    {D : Set X} (hd : IsClosed D) (hi : ∀ σ, MapsTo (hm.act σ) D D) {x : X} (hx : x ∈ (Z : Set X))
    (hg : MapsTo f (Z : Set X) (N.arithmeticClosure {f x}))
    (ht : ∀ y ∈ (Z : Set X), f y = f x → y ∈ D) : (Z : Set X) ⊆ D := by
  letI := M.locallyCompactSpace_points
  by_contra h
  let A := Dᶜ ∩ (Z : Set X)
  have hl : IsLocallyClosed A := ⟨_,_,hd.isOpen_compl,Z.isClosed,rfl⟩
  have hu (σ) : MapsTo (hm.act σ) A A := fun _ hy =>
    ⟨hm.mapsTo_compl hi σ hy.1,(hm.image_eq_of_definedOverAlgebraics hz σ).subset (mem_image_of_mem _ hy.2)⟩
  have ha : (Z : Set X) ⊆ D ∪ closure A := by
    intro y hy
    by_cases hw : y ∈ D
    · exact Or.inl hw
    exact Or.inr (subset_closure ⟨hw,hy⟩)
  have hc := (isPreirreducible_iff_isClosed_union_isClosed.mp Z.isIrreducible.2 D (closure A) hd isClosed_closure ha).resolve_left h
  obtain ⟨y,hy,hy'⟩ := hm.exists_solution_of_mem_closure hn hf he hl hu (hc hx) (fun _ hw => hg hw.2)
  exact hy.1 (ht y hy.2 hy')

theorem RegularInCharts.exists_joint_arithmetic_generic (hf : M.RegularInCharts N f) (Z : Subvariety X) :
    ∃ x ∈ (Z : Set X), (Z : Set X) ⊆ M.arithmeticClosure {x} ∧
      (hf.imageClosure Z : Set T) ⊆ N.arithmeticClosure {f x} := by
  letI := M.locallyCompactSpace_points
  let A := M.arithmeticExceptional (Z : Set X)
  let B := N.arithmeticExceptional (f '' (Z : Set X))
  have hc : (A ∪ preimage f '' B).Countable :=
    (M.arithmeticExceptional_countable _).union ((N.arithmeticExceptional_countable _).image _)
  obtain ⟨x,hx,ht⟩ := M.exists_avoiding_countable Z hc (by
    rintro _ (h|⟨Y,hY,rfl⟩)
    · exact ⟨M.isClosed_of_described h.1,h.2⟩
    exact ⟨(N.isClosed_of_described hY.1).preimage hf.continuous,fun h => hY.2 (image_subset_iff.mpr h)⟩)
  have ha := M.arithmeticClosure_singleton_eq hx (show x ∉ ⋃₀ A from by
    rintro ⟨_,hy,hm⟩
    exact ht ⟨_,Or.inl hy,hm⟩)
  have hb := N.arithmeticClosure_singleton_eq (mem_image_of_mem f hx) (show f x ∉ ⋃₀ B from by
    rintro ⟨_,hy,hm⟩
    exact ht ⟨_,Or.inr (mem_image_of_mem _ hy),hm⟩)
  refine ⟨x,hx,?_,?_⟩
  · rw [ha]
    exact M.subset_arithmeticClosure _
  rw [hb]
  exact closure_minimal (N.subset_arithmeticClosure _) (N.arithmeticClosure_closed _)

end ZilberPink.Coordinates.ProjectiveModel
