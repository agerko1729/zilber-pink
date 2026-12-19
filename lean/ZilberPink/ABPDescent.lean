import ZilberPink.ABPProjection
import ZilberPink.GOTransport

/-!
# Zariski descent of classically closed tests

For a regular map, the classical and Zariski closures of the image
of a closed subvariety have the same points. A classically closed
test on the target of a regular surjection is thus algebraic
precisely when its inverse image is algebraic.
-/

namespace ZilberPink.Coordinates.ProjectiveModel.RegularInCharts

open Set TopologicalSpace

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T] {n m : ℕ}
    {M : ProjectiveModel X n} {N : ProjectiveModel T m} {f : X → T} (hf : M.RegularInCharts N f)

theorem imageClosure_classical (Z : Subvariety X) :
    N.value ⁻¹' (hf.imageClosure Z : Set T) = closure (N.point '' (f '' (Z : Set X))) := by
  let g := fun x => (Product.mk x (f x) : M.Product N)
  have hg := hf.isClosedEmbedding_graph
  let Y : Subvariety (M.Product N) := ⟨g '' (Z : Set X),
    Z.isIrreducible.image g hg.continuous.continuousOn, hg.isClosedMap _ Z.isClosed⟩
  have he : Product.snd '' (Y : Set (M.Product N)) = f '' (Z : Set X) := by
    change Product.snd '' (g '' (Z : Set X)) = _
    rw [image_image]
  apply Subset.antisymm
  · intro t ht
    change N.value t ∈ closure (f '' (Z : Set X)) at ht
    rw [← he] at ht ⊢
    exact M.snd_mem_classical_closure N Y ht
  refine closure_minimal ?_ ((hf.imageClosure Z).isClosed.preimage N.continuous_value)
  rintro _ ⟨x,hx,rfl⟩
  change x ∈ closure (f '' (Z : Set X))
  exact subset_closure hx

theorem denseRange_onPoints_of_dense [IrreducibleSpace X] [IrreducibleSpace T] (hd : DenseRange f) :
    DenseRange hf.onPoints := by
  have hh := hf.imageClosure_classical (whole X)
  rw [hf.imageClosure_whole hd] at hh
  intro t
  have ht : t ∈ closure (N.point '' (f '' (whole X : Set X))) := hh ▸ mem_univ (N.value t)
  refine closure_mono ?_ ht
  rintro _ ⟨_,⟨x,_,rfl⟩,rfl⟩
  exact ⟨M.point x,rfl⟩

include hf in
theorem isClosed_image_of_classical {A : Set X} (hA : IsClosed A)
    (h : IsClosed (N.value ⁻¹' (f '' A))) : IsClosed (f '' A) := by
  letI := M.noetherian
  obtain ⟨S,hS,hcl,hir,he⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hA
  have he' : f '' A = ⋃ B ∈ S, closure (f '' B) := by
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      rw [he] at hx
      obtain ⟨B,hB,hx⟩ := hx
      exact mem_iUnion₂.mpr ⟨B,hB,subset_closure ⟨x,hx,rfl⟩⟩
    refine iUnion₂_subset fun B hB t ht => ?_
    let Z : Subvariety X := ⟨B,hir B hB,hcl B hB⟩
    have hh : N.point t ∈ N.value ⁻¹' (hf.imageClosure Z : Set T) := ht
    rw [hf.imageClosure_classical Z] at hh
    refine closure_minimal ?_ h hh
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨x,he.symm ▸ mem_sUnion.mpr ⟨B,hB,hx⟩,rfl⟩
  rw [he']
  exact hS.isClosed_biUnion (fun _ _ => isClosed_closure)

include hf in
theorem isClosed_iff_preimage (ho : Function.Surjective f) {A : Set T} (h : IsClosed (N.value ⁻¹' A)) :
    IsClosed A ↔ IsClosed (f ⁻¹' A) := by
  refine ⟨fun ha => ha.preimage hf.continuous, fun ha => ?_⟩
  rw [← ho.image_preimage A] at h ⊢
  exact hf.isClosed_image_of_classical ha h

end ZilberPink.Coordinates.ProjectiveModel.RegularInCharts
