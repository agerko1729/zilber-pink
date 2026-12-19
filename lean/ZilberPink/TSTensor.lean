import ZilberPink.ARRegularHom
import ZilberPink.ENAction
import ZilberPink.MTBlock

/-!
# Rational representations on tensor expressions

Start from the standard representation, its dual and trivial
representations. Ordered direct sums and Kronecker products
give finite sums of tensor words with no size bound.
-/

namespace ZilberPink.Coordinates

variable {r s t : ℕ} {G : Set (Mat r)} {F : Mat r → Mat s} {K : Mat r → Mat t}

open scoped Kronecker

def tensorMatrix (A : Mat s) (B : Mat t) : Mat (s * t) :=
  (A ⊗ₖ B).submatrix finProdFinEquiv.symm finProdFinEquiv.symm

theorem tensorMatrix_entry (A : Mat s) (B : Mat t) (i j : Fin (s * t)) :
    tensorMatrix A B i j = A (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 *
      B (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 := rfl

namespace RegularHom

theorem inverseTranspose (hG : RationalGroup G) : RegularHom G (fun T : Mat r => T⁻¹.transpose) where
  regular i j := FrameRegular.inv_entry j i
  one := by simp
  mul _ _ _ _ := by rw [Matrix.mul_inv_rev, Matrix.transpose_mul]
  map σ A hA := by
    have he : (A.map σ)⁻¹ = A⁻¹.map σ := (EndHodge.map_inv σ.toRingHom (hG.det_ne hA)).symm
    rw [he]
    rfl

theorem tensorMatrix (h : RegularHom G F) (k : RegularHom G K) :
    RegularHom G (fun T => Coordinates.tensorMatrix (F T) (K T)) where
  regular i j := by
    simp only [tensorMatrix_entry]
    exact (h.regular _ _).mul (k.regular _ _)
  one := by rw [h.one, k.one, Coordinates.tensorMatrix, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]
  mul A hA B hB := by
    rw [h.mul A hA B hB, k.mul A hA B hB]
    unfold Coordinates.tensorMatrix
    rw [Matrix.submatrix_mul_equiv, Matrix.mul_kronecker_mul]
  map σ A hA := by
    rw [h.map σ A hA, k.map σ A hA]
    ext i j
    exact (map_mul σ _ _).symm

theorem sumMatrix (h : RegularHom G F) (k : RegularHom G K) :
    RegularHom G (fun T => HodgeSum.block (F T) (K T)) where
  regular i j := by
    induction i using Fin.addCases <;> induction j using Fin.addCases
    · simp only [HodgeSum.block_ll]
      exact h.regular _ _
    · simp only [HodgeSum.block_lr]
      exact FrameRegular.const 0
    · simp only [HodgeSum.block_rl]
      exact FrameRegular.const 0
    · simp only [HodgeSum.block_rr]
      exact k.regular _ _
  one := by rw [h.one, k.one, HodgeSum.block_one]
  mul A hA B hB := by rw [h.mul A hA B hB, k.mul A hA B hB, HodgeSum.block_mul]
  map σ A hA := by
    rw [h.map σ A hA, k.map σ A hA]
    exact (HodgeSum.block_map _ _ σ.toRingHom).symm

end RegularHom

/-- The second index records the dimension of the result. -/
inductive TensorExpr (r : ℕ) : ℕ → Type
  | standard : TensorExpr r r
  | dual : TensorExpr r r
  | trivial (s : ℕ) : TensorExpr r s
  | plus {s t : ℕ} (A : TensorExpr r s) (B : TensorExpr r t) : TensorExpr r (s + t)
  | tensor {s t : ℕ} (A : TensorExpr r s) (B : TensorExpr r t) : TensorExpr r (s * t)

namespace TensorExpr

noncomputable def action : {s : ℕ} → TensorExpr r s → Mat r → Mat s
  | _, .standard, T => T
  | _, .dual, T => T⁻¹.transpose
  | _, .trivial _, _ => 1
  | _, .plus A B, T => HodgeSum.block (A.action T) (B.action T)
  | _, .tensor A B, T => tensorMatrix (A.action T) (B.action T)

theorem regularHom (A : TensorExpr r s) (hG : RationalGroup G) : RegularHom G A.action := by
  induction A with
  | standard => exact ⟨FrameRegular.entry, rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩
  | dual => exact RegularHom.inverseTranspose hG
  | trivial s =>
    change RegularHom G (fun _ => (1 : Mat s))
    exact ⟨fun i j => FrameRegular.const _, rfl, fun _ _ _ _ => (one_mul _).symm, by simp⟩
  | plus _ _ h k => exact h.sumMatrix k
  | tensor _ _ h k => exact h.tensorMatrix k

end TensorExpr
end ZilberPink.Coordinates
