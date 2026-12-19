import ZilberPink.OrbitBoundProjection
import ZilberPink.GenericFibers
import ZilberPink.ZLBase

/-!
# Components above an irreducible closed set under a classically open regular map
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace ProjectiveModel.RegularInCharts

variable {A B : ModelObj} {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f)

/-- Each component has a Zariski open patch meeting no other component. -/
theorem component_patch {D : Set A.X} (hd : IsClosed D) {W : Subvariety A.X}
    (hw : W ∈ maximalMembers (inside D)) :
    ∃ U : Set A.X, IsOpen U ∧ ((W : Set A.X) ∩ U).Nonempty ∧ D ∩ U ⊆ W := by
  letI := A.M.noetherian
  letI := A.M.locallyCompactSpace_points
  letI := A.M.t1
  let F := (fun Z : Subvariety A.X => (Z : Set A.X)) '' (maximalMembers (inside D) \ {W})
  have hh : F.Finite := ((finite_maximalMembers_inside hd).subset diff_subset).image _
  have hc : ∀ S ∈ F, IsClosed S ∧ ¬ (W : Set A.X) ⊆ S := by
    rintro _ ⟨Z,⟨hz,hn⟩,rfl⟩
    exact ⟨Z.isClosed,fun h => hw.2 Z hz.1 (lt_of_le_of_ne (show W ≤ Z from h) (Ne.symm hn))⟩
  obtain ⟨x,hx,hx'⟩ := A.M.exists_avoiding_countable W hh.countable hc
  have hu : IsClosed (⋃₀ F) := by
    letI := hh.to_subtype
    rw [sUnion_eq_iUnion]
    exact isClosed_iUnion_of_finite fun S : F => (hc S.val S.property).1
  refine ⟨(⋃₀ F)ᶜ,hu.isOpen_compl,⟨x,hx,hx'⟩,?_⟩
  rintro y ⟨hy,hn⟩
  obtain ⟨Z,hZ,hl⟩ := exists_maximal_inside hd (show ZilberPink.point y ∈ inside D from singleton_subset_iff.mpr hy)
  have hm : y ∈ (Z : Set A.X) := hl rfl
  by_cases he : Z = W
  · exact he ▸ hm
  exact (hn ⟨_,⟨Z,⟨hZ,he⟩,rfl⟩,hm⟩).elim

theorem component_dominates_of_open (ho : IsOpenMap hf.onPoints) {C : Subvariety B.X}
    {W : Subvariety A.X} (hw : W ∈ maximalMembers (inside (f ⁻¹' (C : Set B.X)))) :
    hf.imageClosure W = C := by
  apply le_antisymm (show hf.imageClosure W ≤ C from closure_minimal (image_subset_iff.mpr hw.1) C.isClosed)
  obtain ⟨U,hu,⟨x,hx,hx'⟩,hh⟩ := component_patch (C.isClosed.preimage hf.continuous) hw
  have hn := (A.M.eventually_point_iff x (fun y => A.M.value y ∈ U)).mpr (A.M.near_of_isOpen hu hx')
  have he := ho.image_mem_nhds hn
  refine B.M.subset_closed_of_near (hf.imageClosure W).isClosed (show f x ∈ (C : Set B.X) from hw.1 hx)
    ((B.M.eventually_point_iff (f x) (fun y => B.M.value y ∈ (C : Set B.X) → B.M.value y ∈ (hf.imageClosure W : Set B.X))).mp ?_)
  filter_upwards [he] with y hy hC
  obtain ⟨t,ht,rfl⟩ := hy
  exact subset_closure ⟨A.M.value t,hh ⟨hC,ht⟩,rfl⟩

end ProjectiveModel.RegularInCharts
end
end ZilberPink.Coordinates
