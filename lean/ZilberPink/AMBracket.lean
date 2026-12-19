import ZilberPink.AMConstants
import ZilberPink.ATFrame

/-!
# The bracket and its adjoint over a field

Jacobi's identity is applied in the ambient matrix algebra.
-/

namespace ZilberPink.Coordinates.IntegralEmbedding

open Arithmetic EndHodge

variable {r s : ℕ} (E : IntegralEmbedding (r * r) s) (K : Type*) [Field K]

theorem adjoint_mulVec (x y : Fin s → K) : (E.adjointMap K x).mulVec y = E.br K x y := by
  let P : (Fin s → K) →ₗ[K] (Fin s → K) :=
    { toFun := fun u => (E.adjointMap K u).mulVec y
      map_add' := by intros; rw [map_add, Matrix.add_mulVec]
      map_smul' := by intros; rw [map_smul, Matrix.smul_mulVec]; rfl }
  let Q : (Fin s → K) →ₗ[K] (Fin s → K) :=
    { toFun := fun u => E.br K u y
      map_add' := by
        intros
        unfold br
        rw [map_add, add_mul, mul_add, add_sub_add_comm, map_add]
      map_smul' := by
        intros
        unfold br
        rw [map_smul, smul_mul_assoc, mul_smul_comm, ← smul_sub, map_smul]
        rfl }
  change P x = Q x
  suffices P = Q by rw [this]
  apply (Pi.basisFun K (Fin s)).ext
  intro j
  rw [Pi.basisFun_apply]
  change (E.adjointMap K (Pi.single j 1)).mulVec y = _
  rw [E.adjoint_single, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec]
  apply congrArg (E.retract.map (Int.castRingHom K)).mulVec
  let u := (E.entry.map (Int.castRingHom K)).mulVec y
  let X := E.asMatrix K (Pi.single j 1)
  change (pair X 1).mulVec u - (pair 1 X).mulVec u = pack (X * unpack u - unpack u * X)
  have h : unpack ((pair X 1).mulVec u) - unpack ((pair 1 X).mulVec u) = X * unpack u - unpack u * X := by
    rw [unpack_mulVec, unpack_mulVec, mul_one, one_mul]
  rw [← h]
  change _ = pack (unpack ((pair X 1).mulVec u - (pair 1 X).mulVec u))
  rw [pack_unpack]

theorem adjoint_br (h : ∀ x y, E.asMatrix K (E.br K x y) =
    E.asMatrix K x * E.asMatrix K y - E.asMatrix K y * E.asMatrix K x) (x y : Fin s → K) :
    E.adjointMap K (E.br K x y) =
      E.adjointMap K x * E.adjointMap K y - E.adjointMap K y * E.adjointMap K x := by
  apply Matrix.ext_iff_mulVec.mpr
  intro w
  rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  simp only [E.adjoint_mulVec]
  apply (E.left_asMatrix K).injective
  simp only [map_sub, h]
  noncomm_ring

end ZilberPink.Coordinates.IntegralEmbedding
