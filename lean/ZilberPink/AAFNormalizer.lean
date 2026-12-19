import ZilberPink.AAFSubspace
import ZilberPink.ASInvariant

/-!
# A rational matrix subspace at one fiber

Conjugation invariance under the loops and Hodge torus
at that fiber implies invariance under the generic group.
-/

namespace ZilberPink.Coordinates.Variation

open Set EndHodge

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) (z : X) {U : Submodule ℂ (Mat r)}

include hs in
theorem generic_normalizer_of_loop (hr : RationalSpace U)
    (hu : ∀ e ∈ V.monodromyGroup z, e.l ∈ normalizer U)
    (ht : ∀ t : ℂ, t ≠ 0 → torusOperator V.weight V.label (V.H z z) t ∈ normalizer U) :
    V.genericGroup z ⊆ normalizer U := by
  have h (A : Mat r) (ha : A ∈ normalizer U) : MapsTo (action A).mulVec (subspace U) (subspace U) := by
    intro v hv
    change (action A).mulVec v ∈ subspace U
    rw [mem_subspace, action, unpack_mulVec]
    exact ha.2 _ (mem_subspace.mp hv)
  have hl : ∀ e ∈ V.endomorphisms.monodromyGroup z, MapsTo e.l.mulVec (subspace U) (subspace U) := by
    rintro _ ⟨δ, rfl⟩
    rw [V.end_transport]
    exact h _ (hu _ ⟨δ, rfl⟩)
  letI := M.pathConnected_points
  obtain ⟨u, _, hm⟩ := (V.group_isGreatest (whole X)).1
  let γ := PathConnectedSpace.somePath (M.point u) (M.point z)
  let B := V.transportedFrame γ
  have he : V.genericGroup z = pointGroup V.weight V.label B.val :=
    (V.genericGroup_eq_transport hs hm γ).trans
      ((V.transportChange γ).pointGroup_eq (fun _ => (columnSpace_mul _ _ _).symm))
  rw [he]
  apply pointGroup_le _ _ _ (rational_normalizer hr)
  rintro A ⟨t, ha, he⟩
  rw [(torusOperator_iff _ _ _ B.property t A).mpr he]
  have hb : MapsTo (torusOperator 0 (EndHodge.label V.label) (action (V.H z z)) t).mulVec (subspace U) (subspace U) := by
    rw [← action_torusOperator V.weight _ (V.polarized z z (V.covers z)).basis ha]
    exact h _ (ht t ha)
  have h' := V.endomorphisms.transported_stable_of_loop hs _ hl ha hb γ
  change MapsTo (torusOperator 0 (EndHodge.label V.label) (V.endomorphisms.transportedFrame γ).val t).mulVec _ _ at h'
  rw [V.endTorus_eq γ ha] at h'
  refine ⟨torus_invertible _ _ _ B.property (torusOperator_mem _ _ _ B.property ha), fun T hT => ?_⟩
  have hi : pack T ∈ subspace U := mem_subspace.mpr (by rwa [unpack_pack])
  have hk := mem_subspace.mp (h' hi)
  rwa [action, unpack_mulVec, unpack_pack] at hk

end ZilberPink.Coordinates.Variation
