import Mathlib.LinearAlgebra.Matrix.Block
import ZilberPink.MTQuotient

/-!
# Blocks in Hodge coordinates

The ordered disjoint union of two column index sets is
identified with the coordinates of their combined rank.
Either index set may be empty.
-/

namespace ZilberPink.Coordinates.HodgeSum

open Set

variable {r s : ℕ}

def left (v : Vec (r + s)) : Vec r := v ∘ Fin.castAdd s

def right (v : Vec (r + s)) : Vec s := v ∘ Fin.natAdd r

@[simp] theorem left_append (v : Vec r) (u : Vec s) : left (Fin.append v u) = v :=
  funext (Fin.append_left _ _)

@[simp] theorem right_append (v : Vec r) (u : Vec s) : right (Fin.append v u) = u :=
  funext (Fin.append_right _ _)

theorem ext_vec {u v : Vec (r + s)} (h : left u = left v) (k : right u = right v) : u = v :=
  funext fun i => Fin.addCases (congrFun h) (congrFun k) i

section

variable {R : Type*} [CommRing R] (A : Matrix (Fin r) (Fin r) R) (B : Matrix (Fin s) (Fin s) R)

def block : Matrix (Fin (r + s)) (Fin (r + s)) R :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 B)

@[simp] theorem block_ll (i j : Fin r) : block A B (Fin.castAdd s i) (Fin.castAdd s j) = A i j := by
  simp [block, Matrix.reindex_apply]

@[simp] theorem block_lr (i : Fin r) (j : Fin s) : block A B (Fin.castAdd s i) (Fin.natAdd r j) = 0 := by
  simp [block, Matrix.reindex_apply]

@[simp] theorem block_rl (i : Fin s) (j : Fin r) : block A B (Fin.natAdd r i) (Fin.castAdd s j) = 0 := by
  simp [block, Matrix.reindex_apply]

@[simp] theorem block_rr (i j : Fin s) : block A B (Fin.natAdd r i) (Fin.natAdd r j) = B i j := by
  simp [block, Matrix.reindex_apply]

theorem block_det : (block A B).det = A.det * B.det := by
  rw [block, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]

theorem block_one : block (r := r) (s := s) (R := R) 1 1 = 1 := by
  rw [block, Matrix.fromBlocks_one, Matrix.reindex_apply, Matrix.submatrix_one_equiv]

theorem block_mul (C : Matrix (Fin r) (Fin r) R) (D : Matrix (Fin s) (Fin s) R) :
    block A B * block C D = block (A * C) (B * D) := by
  ext i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp [Matrix.mul_apply, Fin.sum_univ_add]

theorem block_map {S : Type*} [CommRing S] (f : R →+* S) :
    (block A B).map f = block (A.map f) (B.map f) := by
  ext i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp

end

variable (A : Mat r) (B : Mat s) (v u : Vec (r + s))

@[simp] theorem left_mulVec : left ((block A B).mulVec v) = A.mulVec (left v) := by
  ext i
  simp [left, Matrix.mulVec, dotProduct, Fin.sum_univ_add]

@[simp] theorem right_mulVec : right ((block A B).mulVec v) = B.mulVec (right v) := by
  ext i
  simp [right, Matrix.mulVec, dotProduct, Fin.sum_univ_add]

theorem pairing_block (Q : Matrix (Fin r) (Fin r) ℚ) (R : Matrix (Fin s) (Fin s) ℚ) :
    pairing (block Q R) v u = pairing Q (left v) (left u) + pairing R (right v) (right u) := by
  simp [pairing, left, right, Fin.sum_univ_add]

variable (a : Fin r → ℤ) (b : Fin s → ℤ)

theorem mem_columns (P : ℤ → Prop) :
    v ∈ columnSpace (block A B) {i | P (Fin.append a b i)} ↔
      left v ∈ columnSpace A {i | P (a i)} ∧ right v ∈ columnSpace B {i | P (b i)} := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [left_mulVec, right_mulVec]
    exact ⟨⟨left t, fun i hi => ht _ (by simpa using hi), rfl⟩,
      ⟨right t, fun i hi => ht _ (by simpa using hi), rfl⟩⟩
  · rintro ⟨⟨u, hu, eu⟩, ⟨t, ht, et⟩⟩
    refine ⟨Fin.append u t, ?_, ext_vec ?_ ?_⟩
    · intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa using hu j
      · simpa using ht j
    · rwa [left_mulVec, left_append]
    · rwa [right_mulVec, right_append]

theorem mem_piece (p : ℤ) :
    v ∈ piece (Fin.append a b) (block A B) p ↔ left v ∈ piece a A p ∧ right v ∈ piece b B p :=
  mem_columns A B v a b (· = p)

theorem mem_step (p : ℤ) :
    v ∈ step (Fin.append a b) (block A B) p ↔ left v ∈ step a A p ∧ right v ∈ step b B p :=
  mem_columns A B v a b (p ≤ ·)

end ZilberPink.Coordinates.HodgeSum
