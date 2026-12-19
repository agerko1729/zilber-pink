import ZilberPink.CauchyGateMatrix
import ZilberPink.FrameTaylorTruncation
import Mathlib.LinearAlgebra.Matrix.Permutation

namespace ZilberPink.FrameTaylor.MatrixClears

open Set Function Filter
open scoped Topology
noncomputable section

open CauchyGate
variable {I J : Type} {L : FieldOfConstants} {N m k : ℕ}

theorem mono {A : Matrix I J ℂ} (h : MatrixClears L N k A) (hk : k ≤ m) : MatrixClears L N m A :=
  fun i j => (h i j).mono hk

theorem add {A B : Matrix I J ℂ} (h : MatrixClears L N k A) (g : MatrixClears L N k B) :
    MatrixClears L N k (A+B) := by
  intro i j
  rw [Clears,Matrix.add_apply,mul_add]
  exact (integers L).add_mem (h i j) (g i j)

theorem sub {A B : Matrix I J ℂ} (h : MatrixClears L N k A) (g : MatrixClears L N k B) :
    MatrixClears L N k (A-B) := fun i j => (h i j).sub (g i j)

theorem blocks {A B C D : Matrix I I ℂ} (ha : MatrixClears L N k A) (hb : MatrixClears L N k B)
    (hc : MatrixClears L N k C) (hd : MatrixClears L N k D) :
    MatrixClears L N k (Matrix.fromBlocks A B C D) := by
  rintro (i|i) (j|j)
  · exact ha i j
  · exact hb i j
  · exact hc i j
  · exact hd i j

variable [DecidableEq I]

theorem permutation (e : Equiv.Perm I) : MatrixClears L N k (e.permMatrix ℂ) := by
  intro i j
  change Clears L N k (if _ then 1 else 0)
  split
  · simpa using (Clears.nat L N 1).mono (Nat.zero_le k)
  · simp [Clears]

theorem one : MatrixClears L N k (1 : Matrix I I ℂ) := by
  simpa using permutation (L := L) (N := N) (k := k) (1 : Equiv.Perm I)

variable [Fintype I]

theorem list {X : Type*} {a : X → Matrix I I ℂ} (s : List X)
    (h : ∀ i ∈ s, MatrixClears L N k (a i)) : MatrixClears L N (k*s.length) (s.map a).prod := by
  induction s with
  | nil => exact one
  | cons i s ih =>
    have hk := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm,List.map_cons,List.prod_cons]
    exact (h i (List.mem_cons_self ..)).mul hk

theorem doubled {A B : Matrix I I ℂ} (h : MatrixClears L N k A) (g : MatrixClears L N k B) :
    MatrixClears L N (3*k) (gate A B) ∧ MatrixClears L N (3*k) (gate A B)⁻¹ := by
  have h11 := ((h.add h).mono (by omega : k ≤ 3*k)).sub
    (((h.mul g).mul h).mono (by omega : k+k+k ≤ 3*k))
  have h12 := ((h.mul g).mono (by omega : k+k ≤ 3*k)).sub one
  have h21 := sub one ((g.mul h).mono (by omega : k+k ≤ 3*k))
  have h22 := g.mono (by omega : k ≤ 3*k)
  rw [inv_gate]
  exact ⟨blocks h11 h12 h21 h22,blocks h22 h21 h12 h11⟩

end
end ZilberPink.FrameTaylor.MatrixClears
