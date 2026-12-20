import ZilberPink.MXBlock
import ZilberPink.ENVariation
import ZilberPink.HCSubobject
import ZilberPink.FFBlockQuotient

/-!
# Adjoint blocks as a Hodge summand

The sum of the endomorphism systems embeds by block diagonal
matrices into the endomorphism system of the original sum.
-/

namespace ZilberPink.Coordinates

open HodgeSum Matrix
noncomputable section

variable {r s : ℕ}

namespace EndHodge

def diagonalBlocks (r s : ℕ) : Matrix (Fin ((r+s)*(r+s))) (Fin (r*r+s*s)) ℂ :=
  fun i j => pack (block (unpack (left (Pi.single j 1))) (unpack (right (Pi.single j 1)))) i

theorem unpack_diagonalBlocks (x : Vec (r*r+s*s)) :
    unpack ((diagonalBlocks r s).mulVec x) = block (unpack (left x)) (unpack (right x)) := by
  ext i j
  simp only [unpack,mulVec,dotProduct,diagonalBlocks,pack_index]
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp [unpack,left,right,Pi.single_apply,eq_comm]

theorem diagonalBlocks_injective : Function.Injective (diagonalBlocks r s).mulVec := by
  intro x y he
  have h := congrArg unpack he
  rw [unpack_diagonalBlocks,unpack_diagonalBlocks] at h
  apply ext_vec
  · simpa only [firstMat_block,pack_unpack] using congrArg (fun A => pack (firstMat A)) h
  simpa only [secondMat_block,pack_unpack] using congrArg (fun A => pack (secondMat A)) h

theorem diagonalBlocks_map (σ : ℂ ≃+* ℂ) : (diagonalBlocks r s).map σ = diagonalBlocks r s := by
  ext i j
  obtain ⟨⟨u,v⟩,rfl⟩ := finProdFinEquiv.surjective i
  change σ (diagonalBlocks r s (Segre.index u v) j) = diagonalBlocks r s (Segre.index u v) j
  simp only [diagonalBlocks,pack_index]
  induction u using Fin.addCases <;> induction v using Fin.addCases <;>
    simp [unpack,left,right,Pi.single_apply,apply_ite]

theorem diagonalBlocks_intertwines {A : Mat r} {B : Mat s} (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    diagonalBlocks r s * block (action A) (action B) = action (block A B) * diagonalBlocks r s := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  apply (show Function.Injective (unpack (r:=r+s) (K:=ℂ)) from Function.LeftInverse.injective pack_unpack)
  simp only [← mulVec_mulVec,unpack_diagonalBlocks,left_mulVec,right_mulVec,action,unpack_mulVec,block_inv hA hB,block_mul]

theorem diagonalBlocks_torus (w : ℤ) (a : Fin r → ℤ) (b : Fin s → ℤ) {A : Mat r} {B : Mat s}
    (hA : A.det ≠ 0) (hB : B.det ≠ 0) {t : ℂ} (ht : t ≠ 0) :
    diagonalBlocks r s * torusOperator 0 (Fin.append (label a) (label b))
      (block (action A) (action B)) t =
    torusOperator 0 (label (Fin.append a b)) (action (block A B)) t * diagonalBlocks r s := by
  have hC : (block A B).det ≠ 0 := by rw [block_det]; exact mul_ne_zero hA hB
  rw [torus_block _ _ _ (action_det_ne hA) (action_det_ne hB),
    ← action_torusOperator w _ hA ht,← action_torusOperator w _ hB ht,
    ← action_torusOperator w _ hC ht,torus_block _ _ _ hA hB]
  exact diagonalBlocks_intertwines (torus_invertible _ _ _ hA (torusOperator_mem _ _ _ hA ht))
    (torus_invertible _ _ _ hB (torusOperator_mem _ _ _ hB ht))

end EndHodge

namespace Variation

open EndHodge

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (W : Variation M s) (hw : V.weight = W.weight)

theorem end_directSum_subobject :
    (V.directSum W hw).endomorphisms.LocalHodgeSubobject (V.endomorphisms.directSum W.endomorphisms rfl) := by
  refine ⟨rfl,fun x => ⟨x,x,diagonalBlocks r s,diagonalBlocks_map,diagonalBlocks_injective,?_⟩⟩
  apply ((V.openPatch x x (V.covers x)).and (W.openPatch x x (W.covers x))).mono
  rintro y ⟨hi,hj⟩
  refine ⟨⟨hi,hj⟩,⟨hi,hj⟩,fun t ht => ?_⟩
  let A := V.H x y
  let B := W.H x y
  have hA : A.det ≠ 0 := (V.polarized _ _ hi).basis
  have hB : B.det ≠ 0 := (W.polarized _ _ hj).basis
  exact diagonalBlocks_torus V.weight V.label W.label hA hB ht

end Variation
end
end ZilberPink.Coordinates
