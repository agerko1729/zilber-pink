import ZilberPink.MLTraceField
import ZilberPink.RepresentationTrace
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix

/-!
# A trace criterion for extensions of the loop image

Equality of matrix spans suffices, for example when the
loop image is dense in the new image over a complete
valued field. Character invariance is still required.
-/

namespace ZilberPink.Arithmetic

open Set

variable {I J L : Type*} [Fintype I]

theorem TraceSeparates.of_span_eq {K : Type*} [Field K] {R : J → Matrix I I K}
    (h : TraceSeparates R) {S : L → Matrix I I K}
    (he : Submodule.span K (range S) = Submodule.span K (range R)) : TraceSeparates S := by
  intro A ha hz
  refine h A (he ▸ ha) fun j => ?_
  have ht : ∀ B ∈ Submodule.span K (range S), (A * B).trace = 0 := by
    intro B hb
    induction hb using Submodule.span_induction with
    | mem B hb => obtain ⟨i, rfl⟩ := hb; exact hz i
    | zero => simp
    | add B C _ _ hB hC => rw [Matrix.mul_add, Matrix.trace_add, hB, hC, add_zero]
    | smul a B _ hB => rw [Matrix.mul_smul, Matrix.trace_smul, hB, smul_zero]
  exact ht _ (he.symm ▸ Submodule.subset_span (mem_range_self j))

theorem TraceSeparates.of_dense {K : Type*} [NontriviallyNormedField K] [CompleteSpace K]
    {R : J → Matrix I I K} (h : TraceSeparates R) {S : L → Matrix I I K}
    (hl : range R ⊆ range S) (hu : range S ⊆ closure (range R)) : TraceSeparates S := by
  apply h.of_span_eq
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono hl)
  exact hu.trans (closure_minimal Submodule.subset_span (Submodule.span K (range R)).closed_of_finiteDimensional)

variable [DecidableEq I] {K Γ : Type*} [Field K] [Group Γ] {N : Subgroup Γ} [N.Normal]

/-- Supply the original trace on the matrix span without
having to descend a splitting decomposition. -/
noncomputable def TraceData.ofSeparatedMatrices (σ : N →* Matrix I I K) (hσ : TraceSeparates σ)
    (hinv : ∀ (g : Γ) (n : N), (σ (conj N g n)).trace = (σ n).trace) :
    TraceData K N (spanAlgebra (matrixRep σ)) where
  ρ := spanRep (matrixRep σ)
  tr := (LinearMap.trace K (I → K)).comp (spanAlgebra (matrixRep σ)).val.toLinearMap
  spans := spanRep_spans _
  nondegenerate := by
    intro x hx
    let e : Matrix I I K ≃ₐ[K] Module.End K (I → K) := Matrix.toLinAlgEquiv'
    have he : e.toLinearMap '' range σ = range (matrixRep σ) := (range_comp e σ).symm
    have hh : x.val ∈ Submodule.span K (range (matrixRep σ)) := by
      rw [← spanAlgebra_eq]
      exact x.property
    rw [← he, ← Submodule.map_span] at hh
    obtain ⟨A, ha, he⟩ := hh
    change e A = x.val at he
    have hz : A = 0 := by
      refine hσ A ha fun n => ?_
      have ht := hx (spanRep (matrixRep σ) n)
      change LinearMap.trace K (I → K) (x.val * e (σ n)) = 0 at ht
      rw [← he, ← map_mul] at ht
      exact (Matrix.trace_toLin'_eq _).symm.trans ht
    exact Subtype.ext (he.symm.trans (by rw [hz, map_zero]; rfl))
  invariant := fun g n => (Matrix.trace_toLin'_eq _).trans ((hinv g n).trans (Matrix.trace_toLin'_eq _).symm)

end ZilberPink.Arithmetic
