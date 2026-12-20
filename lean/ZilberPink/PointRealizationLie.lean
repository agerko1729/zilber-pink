import ZilberPink.PointRealizationHom

/-!
# A loop comparison is onto the monodromy Lie algebra of a full target

Restrict the source group to the inverse image of the generic
target group. The image still contains the matrices of a finite
index subgroup of target monodromy. Its closure therefore
contains the whole generic group, which has prime ideal.
-/

namespace ZilberPink.Coordinates.Variation.LoopMap

open Set MatrixWords
open scoped Matrix.Norms.Elementwise

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r s : ℕ}
    {M : ProjectiveModel X n} {hs : M.Smooth}
    {V : Variation M r} {W : Variation M s} {z : X} {F : Mat r →ₗ[ℂ] Mat s}
    (h : V.LoopMap W z F) (hW : W.FullMonodromyLie hs z)

include h hW

theorem map_monodromy_lie :
    (lieSpace (V.rational_algebraicMonodromy z)).map F = lieSpace (W.rational_algebraicMonodromy z) := by
  letI := M.pathConnected_points
  obtain ⟨x,_,hm⟩ := (W.group_isGreatest (whole X)).1
  let γ := PathConnectedSpace.somePath (M.point x) (M.point z)
  let B := (W.transportedFrame γ).val
  have he : W.genericGroup z = pointGroup W.weight W.label B :=
    (W.genericGroup_eq_transport hs hm γ).trans
      ((W.transportChange γ).pointGroup_eq (fun _ => (columnSpace_mul _ _ _).symm))
  have hB : B.det ≠ 0 := (W.polarized_transportedFrame γ).basis
  have hp : (vanishing (W.genericGroup z)).IsPrime := he.symm ▸ prime_pointGroup W.weight W.label hB
  let G := {T | T ∈ V.algebraicMonodromy z ∧ F T ∈ W.genericGroup z}
  have hG : RationalGroup G := h.regularHom.rational_preimage
    (V.rational_algebraicMonodromy z) (W.rational_genericGroup hs z)
  have hg : G ⊆ V.algebraicMonodromy z := fun _ hT => hT.1
  have hr := h.regularHom.restrict hg
  have hC := hr.rational_image_closure hG
  have hlie : lie (W.algebraicMonodromy z) ⊆ lie (frameClosure (F '' G)) := by
    apply lie_matrixClosure_subset hC (W.integralGenericGroup_relIndex_monodromy hs z)
    rintro _ ⟨hu,δ,rfl⟩
    have hd : (V.transportChange δ).l ∈ G :=
      ⟨mem_matrixClosure _ ⟨δ,rfl⟩,by rw [h δ]; exact hu.2⟩
    exact ⟨(W.transportChange δ).det_left_ne_zero,subset_affine _ ⟨_,hd,h δ⟩⟩
  have hh : W.genericGroup z ⊆ frameClosure (F '' G) := by
    rw [he]
    apply hC.pointGroup_subset_of_lie hB
    rw [← he]
    exact fun _ ht => hlie (hW.ge ht)
  have hF : (fderiv ℂ F 1).toLinearMap = F := by
    change (fderiv ℂ (LinearMap.toContinuousLinearMap F) 1).toLinearMap = _
    rw [ContinuousLinearMap.fderiv]
    rfl
  have hi := hr.map_lieSpace_of_prime_target hG (W.rational_genericGroup hs z) hp
    (fun _ ht => ht.2) (fun _ ht => (hh ht).2)
  rw [hF] at hi
  apply le_antisymm
  · rw [← hF]
    rintro _ ⟨T,hT,rfl⟩
    exact h.regularHom.maps_lie_of_mapsTo h.maps_algebraicMonodromy hT
  exact hW.le.trans (hi.ge.trans (Submodule.map_mono (lieSpace_mono hG (V.rational_algebraicMonodromy z) hg)))

end ZilberPink.Coordinates.Variation.LoopMap
