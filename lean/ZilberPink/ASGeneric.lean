import ZilberPink.MRSpan
import ZilberPink.ATMonodromy
import ZilberPink.ATMatrixSpan

/-!
# The matrix space for the square

When the generic and monodromy Lie algebras coincide,
the loop span is stable under independent left and
right multiplication by generic group elements.
-/

namespace ZilberPink.Coordinates.Variation

open Set Arithmetic

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (z : X)

theorem matrixSpan_eq_loopSpan : (matrixSpan (V.monodromyMatrices z)).toSubmodule = V.loopSpan z := by
  rw [matrixSpan_eq, V.range_monodromyMatrices z]
  rfl

theorem loopSpan_one : (1 : Mat r) ∈ V.loopSpan z := by
  rw [← V.matrixSpan_eq_loopSpan]
  exact (matrixSpan (V.monodromyMatrices z)).one_mem

theorem loopSpan_mul {A B : Mat r} (ha : A ∈ V.loopSpan z) (hb : B ∈ V.loopSpan z) :
    A * B ∈ V.loopSpan z := by
  rw [← V.matrixSpan_eq_loopSpan] at ha hb ⊢
  exact (matrixSpan (V.monodromyMatrices z)).mul_mem ha hb

theorem rational_loopSpan (σ : ℂ ≃+* ℂ) {A : Mat r} (ha : A ∈ V.loopSpan z) :
    A.map σ ∈ V.loopSpan z := by
  have he : V.LoopMap V z LinearMap.id := fun _ => rfl
  exact (he.rational σ ha).1

variable [IrreducibleSpace X] {V z} {hs : M.Smooth} (h : V.FullMonodromyLie hs z)

include h

theorem FullMonodromyLie.generic_le : V.genericGroup z ⊆ V.algebraicMonodromy z := by
  letI := M.pathConnected_points
  obtain ⟨x, _, hm⟩ := (V.group_isGreatest (whole X)).1
  let γ := PathConnectedSpace.somePath (M.point x) (M.point z)
  let B := (V.transportedFrame γ).val
  have he : V.genericGroup z = pointGroup V.weight V.label B :=
    (V.genericGroup_eq_transport hs hm γ).trans
      ((V.transportChange γ).pointGroup_eq (fun _ => (columnSpace_mul _ _ _).symm))
  rw [he]
  apply (V.rational_algebraicMonodromy z).pointGroup_subset_of_lie (V.polarized_transportedFrame γ).basis
  rw [← he]
  exact h.ge

theorem FullMonodromyLie.generic_mem_span {T : Mat r} (ht : T ∈ V.genericGroup z) : T ∈ V.loopSpan z :=
  V.algebraicMonodromy_le_loopSpan z (h.generic_le ht)

end ZilberPink.Coordinates.Variation
