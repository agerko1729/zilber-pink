import ZilberPink.ACPNondense
import ZilberPink.UFSubvarietyModel
import ZilberPink.PGCoordinates

/-!
# Algebraicity of locally principal sets passing the disk test

In a projective model decompose the set itself, with its
induced Zariski topology, into finitely many irreducibles.
In the closure of each member, density forces equality.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set Filter Energy.Hermitian Energy.Hermitian.EndCover
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n} {S : Set X}

open TopologicalSpace

theorem PlotPrincipal.closure_subset_of_meromorphic (h : M.PlotPrincipal S) (hc : IsClosed (M.value ⁻¹' S))
    (hd : M.MeromorphicDiskTest S) {A : Set X} (hi : IsIrreducible A) (he : A ⊆ S) : closure A ⊆ S := by
  let Y : Subvariety X := ⟨closure A,hi.closure,isClosed_closure⟩
  letI := Subtype.irreducibleSpace Y.isIrreducible
  let N := M.onSubvariety Y
  let f : ↥(Y : Set X) → X := Subtype.val
  have hr : N.RegularInCharts M f := (show N.SameCoordinates M f from
    fun y => ⟨1,one_ne_zero,(one_smul ℂ (M.rep y.val)).symm⟩).regular
  have hc' : IsClosed (N.value ⁻¹' (f ⁻¹' S)) := hc.preimage hr.onPoints.continuous
  have he' : Dense (f ⁻¹' S) := by
    intro t
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
    have hs : A ⊆ f '' (f ⁻¹' S) := fun x hx => ⟨⟨x,subset_closure hx⟩,he hx,rfl⟩
    exact closure_mono hs t.property
  have hd' : N.MeromorphicDiskTest (f ⁻¹' S) := fun g hg hm =>
    hd (f ∘ g) (fun t ht => hr.holomorphicCurveAt (hg t ht)) hm
  have hu := PlotPrincipal.eq_univ_of_dense_meromorphic (h.preimage hr) hc' hd' he'
  exact fun x hx => hu.symm.subset (mem_univ (⟨x,hx⟩ : (Y : Set X)))

theorem PlotPrincipal.isClosed_of_meromorphic (h : M.PlotPrincipal S) (hc : IsClosed (M.value ⁻¹' S))
    (hd : M.MeromorphicDiskTest S) : IsClosed S := by
  letI := M.noetherian
  obtain ⟨U,hU,_,hi,he⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible (α := S) isClosed_univ
  let f : S → X := Subtype.val
  have ht : S = ⋃ T ∈ U, closure (f '' T) := by
    ext x
    constructor
    · intro hx
      let t : S := ⟨x,hx⟩
      obtain ⟨T,hT,ht⟩ := he.subset (mem_univ t)
      exact mem_iUnion₂.mpr ⟨T,hT,subset_closure ⟨t,ht,rfl⟩⟩
    intro hx
    obtain ⟨T,hT,ht⟩ := mem_iUnion₂.mp hx
    apply h.closure_subset_of_meromorphic hc hd ((hi T hT).image f continuous_subtype_val.continuousOn) _ ht
    rintro _ ⟨y,_,rfl⟩
    exact y.property
  exact ht.symm ▸ hU.isClosed_biUnion (fun T _ => isClosed_closure (s := f '' T))

theorem PlotPrincipal.closure_subset (h : M.PlotPrincipal S) (hc : IsClosed (M.value ⁻¹' S))
    (hd : M.DiskTest S) {A : Set X} (hi : IsIrreducible A) (he : A ⊆ S) : closure A ⊆ S :=
  h.closure_subset_of_meromorphic hc hd.meromorphic hi he

theorem PlotPrincipal.isClosed (h : M.PlotPrincipal S) (hc : IsClosed (M.value ⁻¹' S))
    (hd : M.DiskTest S) : IsClosed S :=
  h.isClosed_of_meromorphic hc hd.meromorphic

end ZilberPink.Coordinates.ProjectiveModel
