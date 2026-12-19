import ZilberPink.AMBracket
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# Integral matrix of the Killing form

The trace of the product of two bracket matrices has
integral coefficients in the chosen moving lattice.
-/

namespace ZilberPink.Coordinates.IntegralEmbedding

open Arithmetic EndHodge

variable {r s : ℕ} (E : IntegralEmbedding (r*r) s) (K : Type*) [Field K]

noncomputable def killing : LinearMap.BilinForm K (Fin s → K) :=
  LinearMap.mk₂ K (fun x y => (E.adjointMap K x * E.adjointMap K y).trace)
    (by intros; simp only [map_add, add_mul, Matrix.trace_add])
    (by intros; simp only [map_smul, smul_mul_assoc, Matrix.trace_smul])
    (by intros; simp only [map_add, mul_add, Matrix.trace_add])
    (by intros; simp only [map_smul, mul_smul_comm, Matrix.trace_smul])

theorem killing_apply (x y : Fin s → K) :
    E.killing K x y = (E.adjointMap K x * E.adjointMap K y).trace := rfl

def killingMatrix : Square ℤ s := fun i j =>
  (unpack (E.structureMatrix.col i) * unpack (E.structureMatrix.col j)).trace

theorem killing_matrix : (E.killing K).toMatrix' = E.killingMatrix.map (Int.castRingHom K) := by
  have he (i : Fin s) : E.adjointMap K (Pi.single i 1) =
      (unpack (E.structureMatrix.col i)).map (Int.castRingHom K) := by
    change unpack ((E.structureMatrix.map (Int.castRingHom K)).mulVec _) = _
    rw [Matrix.mulVec_single_one]
    rfl
  ext i j
  rw [LinearMap.BilinForm.toMatrix'_apply, killing_apply, he, he, ← Matrix.map_mul]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.map_apply, killingMatrix, map_sum]

theorem killing_nondegenerate_iff [CharZero K] :
    (E.killing K).Nondegenerate ↔ E.killingMatrix.det ≠ 0 := by
  rw [← LinearMap.BilinForm.nondegenerate_toMatrix'_iff, killing_matrix, Matrix.nondegenerate_iff_det_ne_zero]
  change ((Int.castRingHom K).mapMatrix E.killingMatrix).det ≠ 0 ↔ _
  rw [← RingHom.map_det]
  exact Int.cast_ne_zero

end ZilberPink.Coordinates.IntegralEmbedding
