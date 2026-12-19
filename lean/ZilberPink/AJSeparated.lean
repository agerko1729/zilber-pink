import ZilberPink.MLTraceData
import Mathlib.RingTheory.Artinian.Module

/-!
# Semisimplicity from the matrix trace

The Jacobson radical of a finite-dimensional algebra is
nilpotent. Its elements are therefore orthogonal to the
whole algebra for the matrix trace pairing.
-/

namespace ZilberPink.Arithmetic

open Set

variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem semisimpleRing_of_nondegenerate (A : Subalgebra K (Module.End K V))
    (h : ∀ x : A, (∀ y : A, LinearMap.trace K V (x.val * y.val) = 0) → x = 0) :
    IsSemisimpleRing A := by
  haveI : IsArtinianRing A := IsArtinianRing.of_finite K A
  apply IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr
  obtain ⟨n, hn⟩ := IsSemiprimaryRing.isNilpotent (R := A)
  refine bot_unique fun x hx => Ideal.mem_bot.mpr (h x fun y => ?_)
  rw [LinearMap.trace_mul_comm]
  have hm : y * x ∈ Ring.jacobson A := (Ring.jacobson A).mul_mem_left _ hx
  have ht : IsNilpotent (y * x) := ⟨n, hn.le (Ideal.pow_mem_pow hm n)⟩
  exact (LinearMap.isNilpotent_trace_of_isNilpotent (ht.map A.val)).eq_zero

variable {I : Type*} [Fintype I] [DecidableEq I] {σ : G →* Matrix I I K}

theorem TraceSeparates.semisimple (h : TraceSeparates σ) :
    (matrixRep σ).IsSemisimpleRepresentation := by
  let A := spanAlgebra (matrixRep σ)
  haveI : IsSemisimpleRing A := semisimpleRing_of_nondegenerate A (by
    intro x hx
    let e : Matrix I I K ≃ₐ[K] Module.End K (I → K) := Matrix.toLinAlgEquiv'
    have he : e.toLinearMap '' range σ = range (matrixRep σ) := (range_comp e σ).symm
    have hh : x.val ∈ Submodule.span K (range (matrixRep σ)) := by
      rw [← spanAlgebra_eq]
      exact x.property
    rw [← he, ← Submodule.map_span] at hh
    obtain ⟨B, hb, he⟩ := hh
    change e B = x.val at he
    have hz : B = 0 := by
      refine h B hb fun n => ?_
      have ht := hx (spanRep (matrixRep σ) n)
      change LinearMap.trace K (I → K) (x.val * e (σ n)) = 0 at ht
      rw [← he, ← map_mul] at ht
      exact (Matrix.trace_toLin'_eq _).symm.trans ht
    exact Subtype.ext (he.symm.trans (by rw [hz, map_zero]; rfl)))
  exact (semisimple_spanAlgebra_iff _).mpr inferInstance

theorem semisimple_iff_traceSeparates [CharZero K] (σ : G →* Matrix I I K) :
    (matrixRep σ).IsSemisimpleRepresentation ↔ TraceSeparates σ := by
  refine ⟨fun h => ?_, TraceSeparates.semisimple⟩
  haveI := h
  exact fun _ ha hz => matrix_trace_separates σ ha hz

theorem TraceSeparates.semisimple_baseChange (h : TraceSeparates σ)
    (L : Type*) [Field L] [Algebra K L] :
    (matrixRep ((algebraMap K L).mapMatrix.toMonoidHom.comp σ)).IsSemisimpleRepresentation := by
  apply TraceSeparates.semisimple
  have he : (fun g => (σ g).map (algebraMap K K)) = σ := by ext; simp
  exact traceSeparates_change_field (F := K) σ (by rwa [he])

end ZilberPink.Arithmetic
