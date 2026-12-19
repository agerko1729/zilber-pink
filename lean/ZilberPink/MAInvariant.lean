import ZilberPink.MASubsystem
import ZilberPink.RemarkingDomain

/-!
# Which matrix spaces give subsystems

In the based endomorphism variation these are exactly the
rational matrix spaces normalized by both the generic
Mumford–Tate group and algebraic monodromy.
-/

namespace ZilberPink.Coordinates.Variation

open Set EndHodge

variable {X : Type} [TopologicalSpace X] {n r s : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {E : IntegralEmbedding (r * r) s} {U : Submodule ℂ (Mat r)}

theorem Subsystem.markedGroup_le_normalizer (D : V.endomorphisms.Subsystem E) (hE : E.space = subspace U)
    {i x : X} (hi : x ∈ V.patch i) : V.markedGroup i x ⊆ normalizer U := by
  apply pointGroup_le _ _ _ (rational_normalizer (IntegralEmbedding.rational_matrixSpace hE))
  have hB := (V.polarized _ _ hi).basis
  rintro A ⟨a, ha, he⟩
  refine ⟨torus_invertible _ _ _ hB ⟨a, ha, he⟩, fun T ht => ?_⟩
  have hf : E.A * torusOperator 0 D.label (D.H i x) a = action A * E.A := by
    rw [(torusOperator_iff _ _ _ hB a A).mpr he, action_torusOperator _ _ hB ha]
    exact D.compatible _ _ hi a ha
  have hv : pack T ∈ E.space := by rw [hE, mem_subspace, unpack_pack]; exact ht
  have hw := E.mem_space ((torusOperator 0 D.label (D.H i x) a).mulVec (E.L.mulVec (pack T)))
  rw [Matrix.mulVec_mulVec, hf, ← Matrix.mulVec_mulVec, E.project hv, hE, mem_subspace,
    action, unpack_mulVec, unpack_pack] at hw
  exact hw

variable [IrreducibleSpace X] {hs : M.Smooth} {z : X}

theorem Subsystem.genericGroup_le_normalizer (D : V.endomorphisms.Subsystem E) (hE : E.space = subspace U)
    (hs : M.Smooth) (z : X) : V.genericGroup z ⊆ normalizer U := by
  apply V.genericGroup_subset_of_germ hs
  exact (V.openPatch z z (V.covers z)).mono fun _ hi _ => ⟨hi, D.markedGroup_le_normalizer hE hi⟩

@[simp] theorem based_genericGroup (V : Variation M r) (hs : M.Smooth) (z : X) :
    (V.based hs z).genericGroup z = V.genericGroup z := by
  have he : (V.originalLattice z).e.act = id := by
    funext T
    change 1 * T * 1 = T
    rw [one_mul, mul_one]
  rw [based, (V.originalLattice z).genericGroup_eq hs, he, image_id]

theorem Subsystem.based_genericGroup_le_normalizer (D : (V.based hs z).endomorphisms.Subsystem E)
    (hE : E.space = subspace U) : V.genericGroup z ⊆ normalizer U := by
  simpa only [based_genericGroup] using D.genericGroup_le_normalizer hE hs z

theorem exists_matrixSubsystem_iff (V : Variation M r) (hs : M.Smooth) (z : X) (U : Submodule ℂ (Mat r)) :
    (∃ (s : ℕ) (E : IntegralEmbedding (r * r) s),
      E.space = subspace U ∧ Nonempty ((V.based hs z).endomorphisms.Subsystem E)) ↔
      RationalSpace U ∧ V.genericGroup z ⊆ normalizer U ∧ V.algebraicMonodromy z ⊆ normalizer U := by
  constructor
  · rintro ⟨_, _, he, ⟨D⟩⟩
    exact ⟨IntegralEmbedding.rational_matrixSpace he, D.based_genericGroup_le_normalizer he,
      D.based_algebraicMonodromy_le_normalizer he⟩
  rintro ⟨hr, hg, hm⟩
  apply V.exists_matrixSubsystem hs z U hr (fun _ ht => (hg ht).2)
  intro e he T ht
  have h := (hm (mem_matrixClosure _ he)).2 T ht
  rwa [Matrix.inv_eq_right_inv e.lv] at h

end ZilberPink.Coordinates.Variation
