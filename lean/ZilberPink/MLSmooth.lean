import ZilberPink.MLSemisimple
import ZilberPink.NFMonodromy

/-!
# Semisimplicity on a smooth quasi-projective base

Invariant complements and trace separation apply to every
variation, including the variation on the moving adjoint lattice.
No compactness or finite-index restriction is required.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) (z : X)

include hs

theorem monodromy_complement (U : Submodule ℂ (Vec r)) (hU : ∀ e ∈ V.monodromyGroup z, MapsTo e.l.mulVec U U) :
    ∃ W : Submodule ℂ (Vec r), IsCompl U W ∧ ∀ e ∈ V.monodromyGroup z, MapsTo e.l.mulVec W W :=
  V.exists_monodromy_complement (V.normalMonodromy_smooth hs z) U hU

theorem algebraicMonodromy_complement (U : Submodule ℂ (Vec r)) (hU : ∀ T ∈ V.algebraicMonodromy z, MapsTo T.mulVec U U) :
    ∃ W : Submodule ℂ (Vec r), IsCompl U W ∧ ∀ T ∈ V.algebraicMonodromy z, MapsTo T.mulVec W W := by
  obtain ⟨W, hc, hW⟩ := V.monodromy_complement hs z U (fun _ he => hU _ (mem_matrixClosure _ he))
  exact ⟨W, hc, fun _ ht => V.mapsTo_of_algebraicMonodromy hW ht⟩

theorem semisimple_monodromy : (Arithmetic.matrixRep (V.monodromyMatrices z)).IsSemisimpleRepresentation :=
  V.semisimple_monodromy_of_normal (V.normalMonodromy_smooth hs z)

theorem monodromy_trace_separates {A : Mat r}
    (ha : A ∈ Submodule.span ℂ (RationalChange.l '' (V.monodromyGroup z : Set (RationalChange r))))
    (ht : ∀ e ∈ V.monodromyGroup z, (A * e.l).trace = 0) : A = 0 :=
  V.monodromy_trace_separates_of_normal (V.normalMonodromy_smooth hs z) ha ht

theorem algebraicMonodromy_trace_separates {A : Mat r} (ha : A ∈ Submodule.span ℂ (V.algebraicMonodromy z))
    (ht : ∀ e ∈ V.monodromyGroup z, (A * e.l).trace = 0) : A = 0 := by
  apply V.monodromy_trace_separates hs z _ ht
  exact (Submodule.span_le.mpr fun _ h => MatrixWords.affine_mem_span h.2) ha

end ZilberPink.Coordinates.Variation
