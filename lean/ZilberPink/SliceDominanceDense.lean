import ZilberPink.PeriodRationalImageOpen
import ZilberPink.AAGOpenClosed
import ZilberPink.SPRegular

/-!
# Pulling back a dense subset along a dominant regular map
-/

namespace ZilberPink.Coordinates.ProjectiveModel.RegularInCharts

open Set

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T] {n m : ℕ}
    {M : ProjectiveModel X n} {N : ProjectiveModel T m} {f : X → T} (hf : M.RegularInCharts N f)
    (Y : Subvariety X) {H : Set T}

/-- The dense subset need not be constructible. -/
theorem subset_closed_of_dense_image (hs : H ⊆ (hf.imageClosure Y : Set T))
    (ht : (hf.imageClosure Y : Set T) ⊆ closure H) {D : Set X} (hd : IsClosed D)
    (he : (Y : Set X) ∩ f ⁻¹' H ⊆ D) : (Y : Set X) ⊆ D := by
  by_contra hn
  obtain ⟨x,hx,hx'⟩ := not_subset.mp hn
  let S := Dᶜ ∩ (Y : Set X)
  have hi : IsIrreducible S := by
    refine ⟨⟨x,hx',hx⟩,fun U V hU hV ⟨u,⟨hu,hu'⟩,hu''⟩ ⟨v,⟨hv,hv'⟩,hv''⟩ => ?_⟩
    obtain ⟨w,hw,⟨hw₁,hw₂⟩,_,hw₃⟩ := Y.isIrreducible.2 _ _ (hd.isOpen_compl.inter hU)
      (hd.isOpen_compl.inter hV) ⟨u,hu',hu,hu''⟩ ⟨v,hv',hv,hv''⟩
    exact ⟨w,⟨hw₁,hw⟩,hw₂,hw₃⟩
  letI := Subtype.irreducibleSpace hi
  let k := hf.comp (M.sameCoordinates_onOpenClosed hd.isOpen_compl Y.isClosed).regular
  have hh : k.imageClosure (whole ↥S) = hf.imageClosure Y := by
    apply SetLike.coe_injective
    change closure ((f ∘ (Subtype.val : S → X)) '' univ) = closure (f '' (Y : Set X))
    rw [image_comp,image_univ,Subtype.range_val]
    refine Subset.antisymm (closure_mono (image_mono inter_subset_right)) (closure_minimal ?_ isClosed_closure)
    rintro _ ⟨y,hy,rfl⟩
    have hv : y ∈ closure S := by
      apply mem_closure_iff.mpr
      intro U hU hUy
      obtain ⟨v,hv,hv',h₁⟩ := Y.isIrreducible.2 _ _ hU hd.isOpen_compl ⟨y,hy,hUy⟩ ⟨x,hx,hx'⟩
      exact ⟨v,hv',h₁,hv⟩
    exact map_mem_closure hf.continuous hv (fun _ hz => mem_image_of_mem _ hz)
  obtain ⟨U,hU,⟨y,hy,huy⟩,hk⟩ := k.exists_open_in_image (whole ↥S)
  rw [hh] at hy hk
  obtain ⟨t,hu,ht'⟩ := mem_closure_iff.mp (ht hy) _ hU huy
  obtain ⟨z,_,hz⟩ := hk ⟨hs ht',hu⟩
  change f z.val = t at hz
  exact z.property.1 (he ⟨z.property.2,show f z.val ∈ H from hz.symm ▸ ht'⟩)

theorem closure_preimage_dense (hs : H ⊆ (hf.imageClosure Y : Set T))
    (ht : (hf.imageClosure Y : Set T) ⊆ closure H) :
    closure ((Y : Set X) ∩ f ⁻¹' H) = (Y : Set X) :=
  Subset.antisymm (closure_minimal inter_subset_left Y.isClosed)
    (hf.subset_closed_of_dense_image Y hs ht isClosed_closure subset_closure)

end ZilberPink.Coordinates.ProjectiveModel.RegularInCharts
