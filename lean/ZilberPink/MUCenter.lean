import ZilberPink.MRSpan
import ZilberPink.PointCentralizer

/-!
# The center of algebraic monodromy

A matrix commuting with the loop image also commutes
with its Lie algebra. Vanishing of the Lie center forces
the algebraic center to be finite.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (z : X)

def monodromyCenter : Set (Mat r) := {T ∈ V.algebraicMonodromy z | ∀ e ∈ V.monodromyGroup z, Commute T e.l}

theorem monodromyCenter_le : V.monodromyCenter z ⊆ V.monodromyCentralizer z := by
  intro T hT X hX
  have hx := V.lie_le_loopSpan z hX
  clear hX
  induction hx using Submodule.span_induction with
  | mem X hX => obtain ⟨e, he, rfl⟩ := hX; exact (hT.2 e he).symm
  | zero => exact Commute.zero_left _
  | add A B _ _ ha hb => exact ha.add_left hb
  | smul c A _ ha => change (c • A) * T = T * (c • A); rw [smul_mul_assoc, mul_smul_comm, ha.eq]

theorem finite_monodromyCenter [IrreducibleSpace X] (hs : M.Smooth) : (V.monodromyCenter z).Finite := by
  have hG := V.rational_algebraicMonodromy z
  have hC : RationalGroup (V.monodromyCenter z) := hG.centralizer (V.monodromyGroup z)
  have hz (A : Mat r) (hA : A ∈ lie (V.monodromyCenter z)) : A = 0 := by
    apply Submodule.disjoint_def.mp (V.disjoint_monodromyCentralizer z hs (M.fixedPart hs)) A
    · exact lieSpace_mono hC hG (fun _ h => h.1) hA
    · exact lie_subset_submodule (V.monodromyCenter_le z) hA
  have hf : (id '' V.monodromyCenter z).Finite := hC.finite_image_of_exp fun _ _ A ha => by
    simp [hz A ha]
  simpa using hf

variable {V z} {W : Variation M r} {A : Mat r}

theorem LoopMap.maps_conjugation (h : V.LoopMap W z (sandwich A A⁻¹)) (hA : A.det ≠ 0) :
    MapsTo (sandwich A A⁻¹) (V.algebraicMonodromy z) (W.algebraicMonodromy z) := by
  apply (W.rational_algebraicMonodromy z).mapsTo_frameClosure
  · intro i j
    exact FrameRegular.sum Finset.univ fun k => (FrameRegular.sum Finset.univ fun l =>
      (FrameRegular.const (A i l)).mul (FrameRegular.entry l k)).mul (FrameRegular.const (A⁻¹ k j))
  · rintro _ ⟨e, _, rfl⟩
    exact e.det_left_ne_zero
  · exact fun _ ht => (det_conjugate hA).trans_ne ht.1
  · rintro _ ⟨_, ⟨γ, rfl⟩, rfl⟩
    rw [h γ]
    exact mem_matrixClosure _ ⟨γ, rfl⟩

variable [IrreducibleSpace X] {hs : M.Smooth} {B : Mat r}

theorem FullMonodromyLie.torus_le (h : V.FullMonodromyLie hs z) (hB : B.det ≠ 0)
    (ht : hodgeTorus V.weight V.label B ⊆ V.genericGroup z) :
    hodgeTorus V.weight V.label B ⊆ V.algebraicMonodromy z := by
  have hG := V.rational_genericGroup hs z
  have hl := lieSpace_mono (rational_pointGroup _ _ _ hB) hG (pointGroup_le _ _ _ hG ht)
  exact (torus_le_pointGroup _ _ _).trans ((V.rational_algebraicMonodromy z).pointGroup_subset_of_lie hB (hl.trans h.ge))

end ZilberPink.Coordinates.Variation
