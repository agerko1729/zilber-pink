import ZilberPink.AAESpan
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Detecting the least degree by ranks of coefficient matrices
-/

namespace ZilberPink.Precision.Univariate

open Polynomial Module
noncomputable section

variable {I : Type} [Fintype I] (B : ℕ) (p : I → Polynomial ℂ)

def comb (v : I × Fin (B+1) → ℂ) := ∑ j, v j • column B p j

theorem mem_space_iff (a : Polynomial ℂ) :
    a ∈ space B p ↔ ∃ v, comb B p v = a := Submodule.mem_span_range_iff_exists_fun ℂ

def high (k : ℕ) : Matrix (Fin (2*B+1)) (I × Fin (B+1)) ℂ :=
  fun i j => if k ≤ i.val then (column B p j).coeff i.val else 0

theorem high_entry (k : ℕ) (v : I × Fin (B+1) → ℂ) (i : Fin (2*B+1)) :
    (high B p k).mulVec v i = if k ≤ i.val then (comb B p v).coeff i.val else 0 := by
  unfold Matrix.mulVec dotProduct high comb
  split_ifs with h
  · simp only [h,if_true,finsetSum_coeff,coeff_smul,smul_eq_mul,mul_comm]
  simp [h]

variable (hd : ∀ i, (p i).natDegree ≤ B)
include hd

theorem comb_degree (v : I × Fin (B+1) → ℂ) : (comb B p v).natDegree ≤ 2*B := by
  apply natDegree_sum_le_of_forall_le
  intro j _
  apply (natDegree_smul_le _ _).trans
  unfold column
  refine natDegree_mul_le.trans ?_
  rw [natDegree_X_pow]
  have := hd j.1
  have := j.2.isLt
  omega

theorem high_zero (k : ℕ) (v : I × Fin (B+1) → ℂ) :
    (high B p k).mulVec v = 0 ↔ comb B p v = 0 ∨ (comb B p v).natDegree < k := by
  constructor
  · intro hv
    by_cases he : comb B p v = 0
    · exact Or.inl he
    right
    by_contra! hn
    let i : Fin (2*B+1) := ⟨_,Nat.lt_succ_of_le (comb_degree B p hd v)⟩
    have hh := congrFun hv i
    rw [high_entry,if_pos hn,coeff_natDegree] at hh
    exact leadingCoeff_ne_zero.mpr he hh
  intro hv
  ext i
  rw [high_entry,Pi.zero_apply]
  split_ifs with h
  · rcases hv with hv | hv
    · rw [hv,coeff_zero]
    exact coeff_eq_zero_of_natDegree_lt (hv.trans_le h)
  rfl

theorem degree_bound_iff (k : ℕ) :
    (∀ a ∈ space B p, a ≠ 0 → k ≤ a.natDegree) ↔ (high B p 0).rank = (high B p k).rank := by
  let A := high B p 0
  let H := high B p k
  have ha (v) : v ∈ A.mulVecLin.ker ↔ comb B p v = 0 := by
    change A.mulVec v = 0 ↔ _
    simp only [A,high_zero B p hd,Nat.not_lt_zero,or_false]
  have hh (v) : v ∈ H.mulVecLin.ker ↔ comb B p v = 0 ∨ (comb B p v).natDegree < k :=
    high_zero B p hd k v
  have hle : A.mulVecLin.ker ≤ H.mulVecLin.ker := fun v hv => (hh v).mpr (Or.inl ((ha v).mp hv))
  have hA := A.mulVecLin.finrank_range_add_finrank_ker
  have hH := H.mulVecLin.finrank_range_add_finrank_ker
  change _ ↔ finrank ℂ A.mulVecLin.range = finrank ℂ H.mulVecLin.range
  constructor
  · intro h
    have he : A.mulVecLin.ker = H.mulVecLin.ker := by
      refine le_antisymm hle fun v hv => (ha v).mpr ?_
      rcases (hh v).mp hv with he | he
      · exact he
      by_contra hn
      exact he.not_ge (h _ ((mem_space_iff B p _).mpr ⟨v,rfl⟩) hn)
    rw [he] at hA
    omega
  intro hr a hv hn
  have he := Submodule.eq_of_le_of_finrank_eq hle (by omega)
  obtain ⟨v,rfl⟩ := (mem_space_iff B p _).mp hv
  by_contra! h
  exact hn ((ha v).mp (he.ge ((hh v).mpr (Or.inr h))))

end
end ZilberPink.Precision.Univariate
