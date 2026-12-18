import ZilberPink.CompactClasses

/-!
# An exact algebraicity criterion for bounded components

The projections of invariant selections are locally analytic.
If they are Zariski closed, finite coverage follows by Zariski
quasi-compactness, even when the base is not classically compact.
The hypothesis includes arbitrary invariant unions.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X : Type} [TopologicalSpace X] {n r d : ℕ} {M : ProjectiveModel X n} (V : Variation M r)

/-- Algebraicity of the projection of every invariant selection
at each fixed bound, including infinite unions of pieces. -/
def ClosedClassImages : Prop :=
  ∀ (K : ℕ) (S : Set (V.BoundedClass K)),
    (∀ p q, V.ClassStep K p q → p ∈ S → q ∈ S) → IsClosed (BoundedClass.x '' S)

theorem boundedComponents_iff_closedClassImages (hw : V.weight = 0) (hs : M.SmoothOfDim d) :
    V.HasBoundedComponents ↔ V.ClosedClassImages := by
  classical
  constructor
  · exact fun h _ S he => h.isClosed_image S he
  intro h K
  choose T hT using fun x => V.finite_classParts_near hw hs K x
  let D := fun x => {p : V.BoundedClass K | ∃ v ∈ T x, p ∈ V.classPart K x v}
  let U := fun x => (BoundedClass.x '' (D x)ᶜ)ᶜ
  have ho (x : X) : IsOpen (U x) := by
    refine (h K _ ?_).isOpen_compl
    rintro p q he hp ⟨v, hv, hq⟩
    exact hp ⟨v, hv, V.classPart_invariant x v q p he.symm hq⟩
  have hc : (Set.univ : Set X) ⊆ ⋃ x, U x := by
    intro x _
    refine mem_iUnion.mpr ⟨x, ?_⟩
    rintro ⟨p, hp, he⟩
    exact hp ((hT x).self p he)
  letI := M.noetherian
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover U ho hc
  refine ⟨S.biUnion (fun x => (T x).image (V.classPart K x)), ?_, ?_⟩
  · intro p
    obtain ⟨x, hx, hp⟩ := mem_iUnion₂.mp (hS (mem_univ p.x))
    have hd : p ∈ D x := by
      by_contra hn
      exact hp ⟨p, hn, rfl⟩
    obtain ⟨v, hv, he⟩ := hd
    exact ⟨_, Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image_of_mem _ hv⟩, he⟩
  · intro C hC
    obtain ⟨x, _, h'⟩ := Finset.mem_biUnion.mp hC
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp h'
    exact ⟨h K _ (V.classPart_invariant x v), fun _ hp _ hq => V.classPart_connected hp hq⟩

end ZilberPink.Coordinates.Variation
