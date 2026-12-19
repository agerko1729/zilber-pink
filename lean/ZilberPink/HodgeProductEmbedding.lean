import ZilberPink.HodgeProductMatrix
import ZilberPink.MTBlock
import ZilberPink.ENFiltration

/-!
# Recovering a tensor factor in endomorphism coordinates

On the sum of a tensor product and its second factor, a vector
of the first factor acts by tensoring the second summand with
that vector, and by zero on the first summand.
-/

namespace ZilberPink.Coordinates.HodgeProduct

noncomputable section
open Segre
variable {r s : ℕ}

open HodgeSum

def insertColumn (s : ℕ) (v : Vec r) : Matrix (Fin (r*s)) (Fin s) ℂ :=
  fun i j => if (finProdFinEquiv.symm i).2 = j then v (finProdFinEquiv.symm i).1 else 0

@[simp] theorem insertColumn_index (v : Vec r) (i : Fin r) (j k : Fin s) :
    insertColumn s v (index i j) k = if j = k then v i else 0 := by
  simp [insertColumn,index]

theorem box_insertColumn (A : Mat r) (B : Mat s) (v : Vec r) :
    box A B * insertColumn s v = insertColumn s (A.mulVec v) * B := by
  ext u k
  obtain ⟨i,j,rfl⟩ := exists_index u
  rw [Matrix.mul_apply, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  change ∑ l, ∑ m, box A B (index i j) (index l m) * insertColumn s v (index l m) k = _
  simp only [Matrix.mul_apply,box_index,insertColumn_index,mul_ite,ite_mul,mul_zero,zero_mul,
    Finset.sum_ite_eq',Finset.sum_ite_eq,Finset.mem_univ,if_true]
  change ∑ l, A i l * B j k * v l = (∑ l, A i l * v l) * B j k
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _

def carry (s : ℕ) (v : Vec r) : Mat (r*s+s) :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 0 (insertColumn s v) 0 0)

@[simp] theorem carry_ll (v : Vec r) (i j : Fin (r*s)) :
    carry s v (Fin.castAdd s i) (Fin.castAdd s j) = 0 := by simp [carry, Matrix.reindex_apply]

@[simp] theorem carry_lr (v : Vec r) (i : Fin (r*s)) (j : Fin s) :
    carry s v (Fin.castAdd s i) (Fin.natAdd (r*s) j) = insertColumn s v i j := by
  simp [carry, Matrix.reindex_apply]

@[simp] theorem carry_rl (v : Vec r) (i : Fin s) (j : Fin (r*s)) :
    carry s v (Fin.natAdd (r*s) i) (Fin.castAdd s j) = 0 := by simp [carry, Matrix.reindex_apply]

@[simp] theorem carry_rr (v : Vec r) (i j : Fin s) :
    carry s v (Fin.natAdd (r*s) i) (Fin.natAdd (r*s) j) = 0 := by simp [carry, Matrix.reindex_apply]

theorem block_carry (A : Mat r) (B : Mat s) (v : Vec r) :
    block (box A B) B * carry s v = carry s (A.mulVec v) * block (box A B) B := by
  ext i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [Matrix.mul_apply,Fin.sum_univ_add,block_ll,block_lr,block_rl,block_rr,
      carry_ll,carry_lr,carry_rl,carry_rr,mul_zero,zero_mul,Finset.sum_const_zero,add_zero,zero_add]
  rename_i i j
  exact congrFun (congrFun (box_insertColumn A B v) i) j

def inclusion (r s : ℕ) : Matrix (Fin ((r*s+s)*(r*s+s))) (Fin r) ℂ :=
  fun i j => EndHodge.pack (carry s (fun k => if k = j then 1 else 0)) i

theorem inclusion_map (r s : ℕ) (σ : ℂ ≃+* ℂ) : (inclusion r s).map σ = inclusion r s := by
  ext u k
  obtain ⟨i,j,rfl⟩ := exists_index u
  simp only [Matrix.map_apply,inclusion,EndHodge.pack_index]
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [carry_ll,carry_lr,carry_rl,carry_rr,map_zero]
  unfold insertColumn
  split_ifs <;> simp

theorem unpack_inclusion (s : ℕ) (v : Vec r) :
    EndHodge.unpack ((inclusion r s).mulVec v) = carry s v := by
  ext i j
  change ∑ k, inclusion r s (index i j) k * v k = _
  simp only [inclusion,EndHodge.pack_index]
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [carry_ll,carry_lr,carry_rl,carry_rr,zero_mul,Finset.sum_const_zero]
  rename_i i j
  obtain ⟨a,b,rfl⟩ := exists_index i
  by_cases h : b = j <;> simp [h,ite_mul]

theorem inclusion_injective (r : ℕ) (hs : 0 < s) : Function.Injective (inclusion r s).mulVec := by
  intro v w h
  have he := congrArg EndHodge.unpack h
  rw [unpack_inclusion,unpack_inclusion] at he
  let j : Fin s := ⟨0,hs⟩
  funext i
  simpa using congrFun (congrFun he (Fin.castAdd s (index i j))) (Fin.natAdd (r*s) j)

theorem inclusion_mul {A : Mat r} {B : Mat s} (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    inclusion r s * A = EndHodge.action (block (box A B) B) * inclusion r s := by
  let T := block (box A B) B
  have ht : IsUnit T.det := by
    unfold T
    rw [block_det]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero (box_det_ne hA hB) hB)
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
  have hc : T * carry s v = carry s (A.mulVec v) * T := block_carry A B v
  have he : EndHodge.unpack ((inclusion r s).mulVec (A.mulVec v)) =
      EndHodge.unpack ((EndHodge.action T).mulVec ((inclusion r s).mulVec v)) := by
    rw [EndHodge.action,EndHodge.unpack_mulVec,unpack_inclusion,unpack_inclusion,hc,
      mul_assoc,T.mul_nonsing_inv ht,mul_one]
  simpa only [EndHodge.pack_unpack] using congrArg EndHodge.pack he

end
end ZilberPink.Coordinates.HodgeProduct
