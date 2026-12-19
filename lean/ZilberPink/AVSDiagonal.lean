import ZilberPink.ASBetti
import ZilberPink.AVSExtension
import ZilberPink.AMUnique
import ZilberPink.AZAdjoint

/-!
# The diagonal inclusion over every coefficient field

The same integral matrix giving the Betti subobject
intertwines every bracket-preserving extension with
the diagonal restriction of its square.
-/

namespace ZilberPink.Coordinates.Variation.MonodromySplit

open Set Arithmetic EndHodge

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {hs : M.Smooth} {z : X}
    (D : V.MonodromySplit hs z) (B : D.moving.variation.SquareSpan z hs) (K : Type*) [Field K]

noncomputable def diagonalField : (Fin D.s → K) →ₗ[K] (Fin B.s → K) :=
  (B.encodeField K).comp (D.E.adjointMap K)

noncomputable def diagonalInt : Matrix (Fin B.s) (Fin D.s) ℤ :=
  fun i j => B.encodeInt (unpack (D.E.structureMatrix.col j)) i

private theorem adjoint_col (j : Fin D.s) :
    D.E.adjointMap K (Pi.single j 1) = (unpack (D.E.structureMatrix.col j)).map (Int.castRingHom K) := by
  change unpack ((D.E.structureMatrix.map (Int.castRingHom K)).mulVec (Pi.single j 1)) = _
  rw [Matrix.mulVec_single_one]
  rfl

theorem diagonalField_eq : D.diagonalField B K = ((D.diagonalInt B).map (Int.castRingHom K)).mulVecLin := by
  apply (Pi.basisFun K (Fin D.s)).ext
  intro j
  rw [Pi.basisFun_apply, diagonalField, LinearMap.comp_apply, adjoint_col, B.encodeField_cast]
  change _ = ((D.diagonalInt B).map (Int.castRingHom K)).mulVec (Pi.single j 1)
  rw [Matrix.mulVec_single_one]
  rfl

theorem diagonalInt_complex : (D.diagonalInt B).map (Int.castRingHom ℂ) = D.diagonalMatrix B := by
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  change ((D.diagonalInt B).map (Int.castRingHom ℂ)).mulVecLin x = _
  rw [← D.diagonalField_eq, D.diagonalMatrix_mulVec, ← D.E.structureMatrix_complex]
  rfl

theorem decode_diagonalField (x : Fin D.s → K) :
    B.decodeField K (D.diagonalField B K x) = D.E.adjointMap K x := by
  suffices (B.decodeField K).comp (D.diagonalField B K) = D.E.adjointMap K from LinearMap.congr_fun this x
  apply (Pi.basisFun K (Fin D.s)).ext
  intro j
  let T := unpack (D.E.structureMatrix.col j)
  have ht : T.map (Int.castRingHom ℂ) ∈ D.moving.variation.loopSpan z := by
    have h := D.bracket_mem_loopSpan (Pi.single j 1)
    rw [← D.E.structureMatrix_complex, Matrix.mulVec_single_one] at h
    exact h
  rw [Pi.basisFun_apply, diagonalField, LinearMap.comp_apply, LinearMap.comp_apply,
    adjoint_col, B.encodeField_cast, B.decodeField_cast, B.decodeInt_encodeInt ht]

theorem diagonalField_injective [CharZero K] : Function.Injective (D.diagonalField B K) := by
  intro x y h
  have he : D.E.adjointMap K x = D.E.adjointMap K y := by
    rw [← D.decode_diagonalField B K x, ← D.decode_diagonalField B K y, h]
  apply sub_eq_zero.mp
  refine (D.nondegenerate_killing K).1 _ fun v => ?_
  rw [D.E.killing_apply, map_sub, he, sub_self, zero_mul, Matrix.trace_zero]

variable {K} [CharZero K] {Γ : Type*} [Group Γ] {N : Subgroup Γ} [N.Normal]
    (R : D.moving.variation.monodromyGroup z → Square ℤ D.s)
    (hR : ∀ j, (R j).map (Int.castRingHom ℂ) = j.val.l) {σ : N →* Square K D.s}
    (he : Submodule.span K (range σ) = Submodule.span K (range fun j => (R j).map (Int.castRingHom K)))
    (A : D.AdjointExtension σ) (hz : ∀ g, InClosure K (range σ) (A.matrixAction g))

theorem diagonalField_intertwine (g : Γ) (x : Fin D.s → K) :
    (B.fiberAction R hR σ he A.matrixAction hz (fiberDiagonal N g)).mulVec (D.diagonalField B K x) =
      D.diagonalField B K (A.action g x) := by
  change (B.squareAction R hR σ he A.matrixAction hz (g,g)).mulVec _ = _
  rw [B.squareAction_eq, B.sandwichMatrix_mulVec, D.decode_diagonalField]
  apply congrArg (B.encodeField K)
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, A.matrixAction_mulVec, A.matrixAction_mulVec]
  exact A.conjugate_adjoint g x v

end ZilberPink.Coordinates.Variation.MonodromySplit
