import ZilberPink.SurjectiveDominating

/-!
# Smooth pieces of a correspondence and of the closure of its image
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace SmoothPiece

variable {A B : ModelObj} {Y : Subvariety A.X} (S : SmoothPiece A Y)

theorem image_of_whole : S.regular.imageClosure (whole S.B.X) = Y := by
  apply SetLike.coe_injective
  change closure (S.val '' univ) = _
  rw [image_univ,S.closure_range]

theorem dimension_of_whole : sdim (whole S.B.X) = sdim Y := by
  rw [← S.regular.sdim_imageClosure_eq_of_injOn _ S.embedding.injective.injOn,S.image_of_whole]

theorem closure_projection {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f) :
    closure (range (f ∘ S.val)) = (hf.imageClosure Y : Set B.X) := by
  rw [range_comp]
  change closure (f '' range S.val) = closure (f '' (Y : Set A.X))
  rw [← S.closure_range]
  refine Subset.antisymm (closure_mono (image_mono subset_closure)) (closure_minimal ?_ isClosed_closure)
  rintro _ ⟨x,hx,rfl⟩
  exact map_mem_closure hf.continuous hx (fun _ h => mem_image_of_mem _ h)

theorem dense_above {g : B.X → A.X} (hg : B.M.RegularInCharts A.M g) (he : closure (range g) = (Y : Set A.X)) :
    Dense (g ⁻¹' range S.val) := by
  have h : g ⁻¹' range S.val = g ⁻¹' S.U := by
    ext x
    rw [S.range_val]
    exact and_iff_left (he ▸ subset_closure (mem_range_self x))
  rw [h]
  apply (S.isOpen.preimage hg.continuous).dense
  obtain ⟨x,hx,hy⟩ := S.nonempty
  obtain ⟨_,hU,y,rfl⟩ := mem_closure_iff.mp (he.symm ▸ hy) _ S.isOpen hx
  exact ⟨y,hU⟩

end SmoothPiece
end
end ZilberPink.Coordinates
