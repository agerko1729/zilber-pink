import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Compactness.LocallyCompact

/-!
# Compact sets of lifts near an image class

Only one lift of each nearby attained value has to be controlled.
This condition makes sense even when individual fibers are noncompact.
-/

namespace ZilberPink.Coordinates

open Set Filter
open scoped Topology

variable {X Y T : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace T]

/-- Near every limit of the image, all attained values have lifts in
one compact subset of the source. -/
def CompactLifts (f : X → Y) : Prop :=
  ∀ y ∈ closure (range f), ∃ K : Set X, IsCompact K ∧ ∀ᶠ t in 𝓝 y, t ∈ range f → t ∈ f '' K

namespace CompactLifts

variable {f : X → Y}

theorem of_proper [LocallyCompactSpace Y] (hp : IsProperMap f) : CompactLifts f := by
  intro y _
  obtain ⟨K,hK,_,hc⟩ := LocallyCompactSpace.local_compact_nhds y univ univ_mem
  refine ⟨f ⁻¹' K, hp.isCompact_preimage hc, ?_⟩
  filter_upwards [hK] with t ht
  rintro ⟨u,rfl⟩
  exact ⟨u,ht,rfl⟩

theorem of_compact [CompactSpace X] (f : X → Y) : CompactLifts f := by
  intro y _
  exact ⟨univ,isCompact_univ,Eventually.of_forall fun t ht => by rwa [image_univ]⟩

theorem of_comp {g : T → X} (hg : Continuous g) (he : range (f ∘ g) = range f)
    (h : CompactLifts (f ∘ g)) : CompactLifts f := by
  intro y hy
  obtain ⟨K,hK,hgK⟩ := h y (he.symm ▸ hy)
  rw [he] at hgK
  exact ⟨g '' K, hK.image hg, by rw [image_image]; exact hgK⟩

theorem isClosed_range [T2Space Y] (h : CompactLifts f) (hf : Continuous f) : IsClosed (range f) := by
  apply isClosed_of_closure_subset
  intro y hy
  obtain ⟨K,hK,hl⟩ := h y hy
  have hc : y ∈ closure (f '' K) := mem_closure_iff_frequently.mpr
    (((mem_closure_iff_frequently.mp hy).and_eventually hl).mono fun t ht => ht.2 ht.1)
  rw [(hK.image hf).isClosed.closure_eq] at hc
  exact image_subset_range f K hc

theorem exists_compact_in [T2Space Y] [LocallyCompactSpace Y]
    (h : CompactLifts f) (hf : Continuous f) {y : Y} (hy : y ∈ range f)
    {U : Set Y} (hu : U ∈ 𝓝 y) :
    ∃ K : Set X, IsCompact K ∧ MapsTo f K U ∧ ∀ᶠ t in 𝓝 y, t ∈ range f → t ∈ f '' K := by
  obtain ⟨K,hK,hl⟩ := h y (subset_closure hy)
  obtain ⟨C,hC,hsub,hc⟩ := LocallyCompactSpace.local_compact_nhds y U hu
  refine ⟨K ∩ f ⁻¹' C,hK.inter_right (hc.isClosed.preimage hf),fun _ hx => hsub hx.2,?_⟩
  filter_upwards [hl,hC] with t ht hc ht'
  obtain ⟨u,hu,rfl⟩ := ht ht'
  exact ⟨u,⟨hu,hc⟩,rfl⟩

end CompactLifts
end ZilberPink.Coordinates
