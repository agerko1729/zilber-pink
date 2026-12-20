import ZilberPink.LowFamilySegments

/-!
# Local constancy of the interior off a small exceptional locus
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace LowerDimension

variable {d k n q : ℕ}

variable {U S A : Set (Vec d)}

/-- A closed condition that persists at each nonexceptional point
where it holds either has empty interior or holds on the whole ball. -/
theorem Small.fills (h : Small d S) (ho : IsOpen U) (hc : Convex ℝ U)
    (ha : U ∩ closure A ⊆ A) (he : ∀ x ∈ U, x ∈ A → x ∉ S → A ∈ 𝓝 x)
    (hi : (U ∩ interior A).Nonempty) : U ⊆ A := by
  obtain ⟨x,hx,hu,hA⟩ := h.dense_complement.exists_mem_open (ho.inter isOpen_interior) hi
  have hf := (h.pathConnected ho hc ⟨x,hu⟩).isConnected.isPreconnected
  have hh : U \ S ⊆ interior A ∪ (closure A)ᶜ := by
    rintro y ⟨hy,hy'⟩
    by_cases h : y ∈ closure A
    · exact Or.inl (mem_interior_iff_mem_nhds.mpr (he y hy (ha ⟨hy,h⟩) hy'))
    · exact Or.inr h
  have ht := hf.subset_left_of_subset_union isOpen_interior isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left (interior_subset.trans subset_closure)) hh ⟨x,⟨hu,hx⟩,hA⟩
  intro y hy
  refine ha ⟨hy,mem_closure_iff_nhds.mpr ?_⟩
  intro W hW
  obtain ⟨z,⟨hz,hu⟩,hs⟩ := mem_closure_iff_nhds.mp (h.dense_complement y) _ (inter_mem hW (ho.mem_nhds hy))
  exact ⟨z,hz,interior_subset (ht ⟨hu,hs⟩)⟩

end LowerDimension
end
end ZilberPink.Coordinates
