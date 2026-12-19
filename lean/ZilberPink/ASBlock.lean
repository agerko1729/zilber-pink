import ZilberPink.MTBlock

/-!
# A Hom-space as the lower left block
-/

namespace ZilberPink.Coordinates.HodgeSum

variable {r : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin r) (Fin r) R)

def homBlock : Matrix (Fin (r + r)) (Fin (r + r)) R :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 0 0 A 0)

@[simp] theorem homBlock_ll (i j : Fin r) : homBlock A (Fin.castAdd r i) (Fin.castAdd r j) = 0 := by
  simp [-Fin.natAdd_eq_addNat, homBlock, Matrix.reindex_apply]

@[simp] theorem homBlock_lr (i j : Fin r) : homBlock A (Fin.castAdd r i) (Fin.natAdd r j) = 0 := by
  simp [-Fin.natAdd_eq_addNat, homBlock, Matrix.reindex_apply]

@[simp] theorem homBlock_rl (i j : Fin r) : homBlock A (Fin.natAdd r i) (Fin.castAdd r j) = A i j := by
  simp [-Fin.natAdd_eq_addNat, homBlock, Matrix.reindex_apply]

@[simp] theorem homBlock_rr (i j : Fin r) : homBlock A (Fin.natAdd r i) (Fin.natAdd r j) = 0 := by
  simp [-Fin.natAdd_eq_addNat, homBlock, Matrix.reindex_apply]

theorem homBlock_map {S : Type*} [CommRing S] (f : R →+* S) :
    (homBlock A).map f = homBlock (A.map f) := by
  ext i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp [-Fin.natAdd_eq_addNat]

theorem block_mul_homBlock (B C : Matrix (Fin r) (Fin r) R) :
    block B C * homBlock A = homBlock (C * A) := by
  ext i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp [-Fin.natAdd_eq_addNat, Matrix.mul_apply, Fin.sum_univ_add]

theorem homBlock_mul_block (B C : Matrix (Fin r) (Fin r) R) :
    homBlock A * block B C = homBlock (A * B) := by
  ext i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp [-Fin.natAdd_eq_addNat, Matrix.mul_apply, Fin.sum_univ_add]

def homMap (r : ℕ) : Mat r →ₗ[ℂ] Mat (r + r) where
  toFun := homBlock
  map_add' _ _ := by
    ext i j
    induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp [-Fin.natAdd_eq_addNat]
  map_smul' _ _ := by
    ext i j
    induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp [-Fin.natAdd_eq_addNat]

theorem homMap_injective : Function.Injective (homMap r) := by
  intro A B h
  ext i j
  change homBlock A = homBlock B at h
  simpa only [homBlock_rl] using congrFun (congrFun h (Fin.natAdd r i)) (Fin.castAdd r j)

end ZilberPink.Coordinates.HodgeSum
