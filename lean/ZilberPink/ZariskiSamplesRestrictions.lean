import ZilberPink.GenericSliceFamilies
import ZilberPink.CountableModelCharts

/-!
# Countably many restrictions of closed loci to a countable set

For a closed incidence with Noetherian parameter space,
the parameters accepting all of a given subset are determined
by a finite subset. Apply this to a countable family of
coefficient spaces representing all algebraic closed sets.
-/

namespace ZilberPink.Coordinates.ZariskiSamples

open Set TopologicalSpace Filter

private theorem countable_patterns {X T : Type} [Countable X] [TopologicalSpace T] [NoetherianSpace T]
    (R : X → Set T) (hc : ∀ x, IsClosed (R x)) :
    (range (fun y : T => {x | y ∈ R x})).Countable := by
  classical
  let H := fun K : Finset X => {x | ∀ y : T, (∀ z ∈ K, y ∈ R z) → y ∈ R x}
  refine (countable_range H).mono ?_
  rintro _ ⟨y,rfl⟩
  let S := {x | y ∈ R x}
  let U := fun x : S => (R x.val)ᶜ
  obtain ⟨K,hK⟩ := (NoetherianSpace.isCompact (⋃ x, U x)).elim_finite_subcover U
    (fun x => (hc x.val).isOpen_compl) Subset.rfl
  refine ⟨K.image Subtype.val,?_⟩
  ext x
  constructor
  · intro h
    refine h y ?_
    intro z hz
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hz
    exact u.property
  intro hx z hz
  by_contra hn
  obtain ⟨u,hu,he⟩ := mem_iUnion₂.mp (hK (mem_iUnion.mpr ⟨⟨x,hx⟩,hn⟩))
  exact he (hz u.val (Finset.mem_image.mpr ⟨u,hu,rfl⟩))

variable (B : ModelObj)

theorem countable_closed_restrictions {S : Set B.X} (hs : S.Countable) :
    {T : Set B.X | ∃ Z : Set B.X, IsClosed Z ∧ T = S ∩ Z}.Countable := by
  letI := hs.to_subtype
  let p := fun (F : GenericSlice.Families B) (y : (GenericSlice.Param F.1).X) => S ∩ GenericSlice.fiber F y
  have hh (F : GenericSlice.Families B) : (range (p F)).Countable := by
    let P := GenericSlice.Param F.1
    letI := P.M.noetherian
    let R := fun x : S => {y : P.X | x.val ∈ GenericSlice.fiber F y}
    have hc (x : S) : IsClosed (R x) := by
      let h := P.M.regular_const B.M x.val
      exact (GenericSlice.closed_incidence F).preimage (h.segreMk (h.segreMk P.M.regular_id)).continuous
    refine ((countable_patterns R hc).image (fun T : Set S => Subtype.val '' T)).mono ?_
    rintro _ ⟨y,rfl⟩
    refine ⟨_,mem_range_self y,?_⟩
    ext x
    exact ⟨fun ⟨u,hu,he⟩ => he ▸ ⟨u.property,hu⟩, fun h => ⟨⟨x,h.1⟩,h.2,rfl⟩⟩
  refine (countable_iUnion hh).mono ?_
  rintro _ ⟨Z,hZ,rfl⟩
  obtain ⟨F,y,rfl⟩ := GenericSlice.exists_family hZ
  exact mem_iUnion.mpr ⟨F,mem_range_self y⟩

theorem countable_subset (S : Set B.X) : ∃ T ⊆ S, T.Countable ∧ closure T = closure S := by
  let Y := B.M.value ⁻¹' S
  obtain ⟨T,hc,hd⟩ := exists_countable_dense Y
  let f := fun x : Y => B.M.value x.val
  have hf : Continuous f := B.M.continuous_value.comp continuous_subtype_val
  have ht : f '' T ⊆ S := by rintro _ ⟨x,_,rfl⟩; exact x.property
  refine ⟨f '' T, ht,hc.image _,subset_antisymm (closure_mono ht) (closure_minimal ?_ isClosed_closure)⟩
  intro x hx
  exact (closure_minimal (subset_preimage_image f T |>.trans (preimage_mono subset_closure))
    (isClosed_closure.preimage hf)) (hd ⟨B.M.point x,hx⟩)

end ZilberPink.Coordinates.ZariskiSamples
