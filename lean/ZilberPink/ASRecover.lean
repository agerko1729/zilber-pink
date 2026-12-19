import ZilberPink.ASDiagonal
import ZilberPink.ASHodge
import ZilberPink.MMMonodromy
import ZilberPink.AMConstants

/-!
# Recovering the moving representation on the diagonal

The adjoint embedding lands in the loop span. In the
markings at the base point it is a single injective
matrix respecting the loops and the Hodge torus.
-/

namespace ZilberPink.Coordinates.Variation.MonodromySplit

open Set HodgeSum EndHodge

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {z : X} {hs : M.Smooth} (D : V.MonodromySplit hs z)
    (B : D.moving.variation.SquareSpan z hs)

noncomputable def diagonalMatrix : Matrix (Fin B.s) (Fin D.s) ℂ :=
  LinearMap.toMatrix' (B.encode.comp ((unpackEquiv D.s).toLinearMap.comp D.E.bracketMatrix.mulVecLin))

theorem diagonalMatrix_mulVec (v : Vec D.s) :
    (D.diagonalMatrix B).mulVec v = B.encode (unpack (D.E.bracketMatrix.mulVec v)) :=
  LinearMap.toMatrix'_mulVec _ _

theorem bracket_mem_loopSpan (v : Vec D.s) :
    unpack (D.E.bracketMatrix.mulVec v) ∈ D.moving.variation.loopSpan z := by
  apply D.moving.variation.lie_le_loopSpan z
  change D.E.bracketMatrix.mulVec v ∈ D.moving.variation.monodromySpace z
  rw [← D.bracketMatrix_range]
  exact ⟨v, rfl⟩

theorem diagonalMatrix_injective : Function.Injective (D.diagonalMatrix B).mulVec := by
  intro x y h
  rw [D.diagonalMatrix_mulVec, D.diagonalMatrix_mulVec] at h
  exact D.bracketMatrix_injective ((unpackEquiv D.s).injective
    (B.encode_inj (D.bracket_mem_loopSpan x) (D.bracket_mem_loopSpan y) h))

theorem diagonalMatrix_loop (γ : Path (M.point z) (M.point z)) :
    (B.diagonal.transportChange γ).l * D.diagonalMatrix B =
      D.diagonalMatrix B * (D.moving.variation.transportChange γ).l := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, D.diagonalMatrix_mulVec, D.diagonalMatrix_mulVec,
    B.diagonal_transport γ (D.bracket_mem_loopSpan v), Matrix.mulVec_mulVec, D.bracketMatrix_transport,
    ← Matrix.mulVec_mulVec, action, unpack_mulVec]

theorem diagonalMatrix_integral :
    ∃ P : Matrix (Fin B.s) (Fin D.s) ℤ, P.map (Int.castRingHom ℂ) = D.diagonalMatrix B := by
  let T := fun j => homBlock (unpack (D.E.structureMatrix.col j))
  refine ⟨fun i j => B.E.retract.mulVec (pack (T j)) i, Matrix.ext fun i j => ?_⟩
  have he := D.diagonalMatrix_mulVec B (Pi.single j 1)
  rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one] at he
  let f := Int.castRingHom ℂ
  have hh : (T j).map f = homBlock (unpack (D.E.bracketMatrix.col j)) := by
    rw [homBlock_map, ← D.E.structureMatrix_complex]
    rfl
  change f (B.E.retract.mulVec (pack (T j)) i) = (D.diagonalMatrix B).col j i
  rw [he, f.map_mulVec]
  change B.E.L.mulVec (pack ((T j).map f)) i = _
  rw [hh]
  rfl

theorem diagonalMatrix_torus {t : ℂ} (ht : t ≠ 0) :
    torusOperator 0 B.diagonal.label (B.diagonal.H z z) t * D.diagonalMatrix B =
      D.diagonalMatrix B * torusOperator 0 D.moving.label (D.moving.H z z) t := by
  let A := torusOperator 0 D.moving.label (D.moving.H z z) t
  have ha := D.bracketMatrix_torus (D.moving.variation.covers z) ht
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  have he : unpack (D.E.bracketMatrix.mulVec (A.mulVec v)) =
      A * unpack (D.E.bracketMatrix.mulVec v) * A⁻¹ := by
    rw [Matrix.mulVec_mulVec, ha, ← Matrix.mulVec_mulVec, action, unpack_mulVec]
  have hh := D.bracket_mem_loopSpan (A.mulVec v)
  rw [he] at hh
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, D.diagonalMatrix_mulVec, D.diagonalMatrix_mulVec, he]
  exact B.torus_encode (D.bracket_mem_loopSpan v) ht A rfl hh

end ZilberPink.Coordinates.Variation.MonodromySplit
