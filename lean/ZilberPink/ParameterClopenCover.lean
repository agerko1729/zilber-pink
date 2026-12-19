import ZilberPink.ParameterClosedFiber

/-!
# Restriction of a finite covering to a path component
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open Separation Polynomial
namespace Equation

open Topology
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {π : X → Y}

theorem path_local [LocPathConnectedSpace Y] (h : IsLocalHomeomorph π) :
    LocPathConnectedSpace X := by
  constructor
  intro x
  rw [hasBasis_self]
  intro U hU
  obtain ⟨e,he,_⟩ := h x
  have ht := e.map_source he
  have hV : e.target ∩ e.symm ⁻¹' U ∈ 𝓝 (e x) := by
    refine inter_mem (e.open_target.mem_nhds ht) ((e.symm.continuousAt ht).preimage_mem_nhds ?_)
    rwa [e.left_inv he]
  obtain ⟨V,⟨hn,hp⟩,hs⟩ := (path_connected_basis (e x)).mem_iff.mp hV
  refine ⟨e.symm '' V,?_,hp.image' (e.symm.continuousOn.mono (hs.trans inter_subset_left)),
    image_subset_iff.mpr (hs.trans inter_subset_right)⟩
  filter_upwards [(e.continuousAt he).preimage_mem_nhds hn,e.open_source.eventually_mem he] with y hy hh
  exact ⟨e y,hy,e.left_inv hh⟩

theorem finite_cover_of_closed [T2Space X] (hc : IsClosedMap π) (hl : IsLocalHomeomorph π)
    (hf : ∀ y, (π ⁻¹' {y}).Finite) : IsCoveringMap π := by
  refine fun y => hc.isEvenlyCovered_of_openPartialHomeomorph (hf y) fun x _ => ?_
  obtain ⟨e,he,h⟩ := hl x
  exact ⟨e,he,h.symm⟩
theorem component_cover [T2Space X] [LocPathConnectedSpace X]
    (hc : IsClosedMap π) (hl : IsLocalHomeomorph π) (hf : ∀ y, (π ⁻¹' {y}).Finite) (b : X) :
    let f := π ∘ (Subtype.val : pathComponent b → X)
    IsCoveringMap f ∧ ∀ y, (f ⁻¹' {y}).Finite ∧ (f ⁻¹' {y}).ncard ≤ (π ⁻¹' {y}).ncard := by
  intro f
  have he (y) : (f ⁻¹' {y}).Finite ∧ (f ⁻¹' {y}).ncard ≤ (π ⁻¹' {y}).ncard := by
    have hb : Subtype.val '' (f ⁻¹' {y}) ⊆ π ⁻¹' {y} := image_subset_iff.mpr Subset.rfl
    refine ⟨((hf y).subset hb).of_finite_image Subtype.val_injective.injOn,?_⟩
    simpa only [ncard_image_of_injective _ Subtype.val_injective] using ncard_le_ncard hb (hf y)
  refine ⟨finite_cover_of_closed (hc.comp (IsClosed.pathComponent b).isClosedMap_subtype_val)
    (hl.comp ?_) (fun y => (he y).1),he⟩
  exact (IsOpen.pathComponent b).isOpenEmbedding_subtypeVal.isLocalHomeomorph

end Equation
end
end ZilberPink.Energy.Characters
