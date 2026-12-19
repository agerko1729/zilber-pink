import ZilberPink.ASGeneric
import ZilberPink.ASBlock
import ZilberPink.MUBased

/-!
# The square subsystem in reference coordinates

Two independent copies act on the loop span by left and
inverse right multiplication. We realize this as a subspace
of the endomorphisms of their direct sum.
-/

namespace ZilberPink.Coordinates.Variation

open Set HodgeSum

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel Y m}
    (V : Variation M r) (z : X)

noncomputable def homSpan : Submodule ℂ (Mat (r + r)) := (V.loopSpan z).map (homMap r)

theorem homBlock_mem {T : Mat r} (ht : T ∈ V.loopSpan z) : homBlock T ∈ V.homSpan z :=
  ⟨T, ht, rfl⟩

theorem rational_homSpan : RationalSpace (V.homSpan z) := by
  rintro σ _ ⟨A, ha, rfl⟩
  change (homBlock A).map σ.toRingHom ∈ _
  rw [homBlock_map]
  exact V.homBlock_mem z (V.rational_loopSpan z σ ha)

theorem homSpan_normalizer {A B : Mat r} (ha : A ∈ V.algebraicMonodromy z)
    (hb : B ∈ V.algebraicMonodromy z) : block A B ∈ normalizer (V.homSpan z) := by
  refine ⟨by rw [block_det]; exact mul_ne_zero ha.1 hb.1, ?_⟩
  rintro _ ⟨T, ht, rfl⟩
  change block A B * homBlock T * (block A B)⁻¹ ∈ _
  rw [block_inv ha.1 hb.1, block_mul_homBlock, homBlock_mul_block]
  apply V.homBlock_mem z
  exact V.loopSpan_mul z (V.loopSpan_mul z (V.algebraicMonodromy_le_loopSpan z hb) ht)
    (V.algebraicMonodromy_le_loopSpan z ((V.rational_algebraicMonodromy z).inv_mem ha))

variable [IrreducibleSpace Y] (S T : Variation N r) (hw : S.weight = T.weight) (y : Y) (hy : N.Smooth)

include hy in
theorem joint_generic_normalizes (hs : S.genericGroup y ⊆ V.algebraicMonodromy z)
    (ht : T.genericGroup y ⊆ V.algebraicMonodromy z) :
    (S.directSum T hw).genericGroup y ⊆ normalizer (V.homSpan z) := by
  let W := S.directSum T hw
  letI := N.pathConnected_points
  obtain ⟨u, _, hm⟩ := (W.group_isGreatest (whole Y)).1
  let γ := PathConnectedSpace.somePath (N.point u) (N.point y)
  let B := W.transportedFrame γ
  have he : W.genericGroup y = pointGroup W.weight W.label B.val :=
    (W.genericGroup_eq_transport hy hm γ).trans
      ((W.transportChange γ).pointGroup_eq (fun _ => (columnSpace_mul _ _ _).symm))
  change W.genericGroup y ⊆ _
  rw [he]
  apply pointGroup_le _ _ _ (rational_normalizer (V.rational_homSpan z))
  rintro A ⟨a, ha, he⟩
  rw [(torusOperator_iff _ _ _ B.property a A).mpr he]
  change torusOperator S.weight (Fin.append S.label T.label) ((S.directSum T hw).transportedFrame γ).val a ∈ _
  rw [S.directSum_transportedFrame, torus_block _ _ _ (S.transportedFrame γ).property (T.transportedFrame γ).property]
  apply V.homSpan_normalizer z
  · exact hs (S.torus_transportedFrame γ (torusOperator_mem _ _ _ (S.transportedFrame γ).property ha))
  rw [hw]
  exact ht (T.torus_transportedFrame γ (torusOperator_mem _ _ _ (T.transportedFrame γ).property ha))

theorem exists_homSpan_subsystem (hs : S.genericGroup y ⊆ V.algebraicMonodromy z)
    (ht : T.genericGroup y ⊆ V.algebraicMonodromy z)
    (hs' : S.monodromyGroup y ≤ V.monodromyGroup z) (ht' : T.monodromyGroup y ≤ V.monodromyGroup z) :
    ∃ (s : ℕ) (E : IntegralEmbedding ((r + r) * (r + r)) s),
      E.space = EndHodge.subspace (V.homSpan z) ∧ Nonempty (((S.directSum T hw).based hy y).endomorphisms.Subsystem E) := by
  apply (S.directSum T hw).exists_matrixSubsystem hy y _ (V.rational_homSpan z)
  · exact fun _ h => (V.joint_generic_normalizes z S T hw y hy hs ht h).2
  rintro _ ⟨γ, rfl⟩
  let e := (S.directSum T hw).transportChange γ
  have h : e.l ∈ normalizer (V.homSpan z) := by
    change ((S.directSum T hw).transportChange γ).l ∈ _
    rw [S.directSum_transport]
    exact V.homSpan_normalizer z (mem_matrixClosure _ (hs' ⟨γ, rfl⟩)) (mem_matrixClosure _ (ht' ⟨γ, rfl⟩))
  intro A ha
  change e.l * A * e.v ∈ _
  rw [← Matrix.inv_eq_right_inv e.lv]
  exact h.2 A ha

end ZilberPink.Coordinates.Variation
