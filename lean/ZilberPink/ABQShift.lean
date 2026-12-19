import ZilberPink.ABGIndex
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The exact loss from the upper band

Any shift clearing the enlargement works. The normalized
logarithm of the lattice index contributes positively
when subtracting the upper band from the original size.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]

def digits (k : ℝ) (s : ℕ) : ℝ := (s:ℝ) * Real.log 2 / Real.log k

variable {E Γ : Type} [AddCommGroup E] [Module R E] [Group Γ]

namespace Action

variable (A : Action Γ E)

def index : ℕ := A.embedding.range.toAddSubgroup.index

def Clears (s : ℕ) : Prop := multiples A.Enlargement s ≤ A.embedding.range

def topOrder (s : ℕ) : ℕ := (multiples A.Enlargement s).toAddSubgroup.relIndex A.embedding.range.toAddSubgroup

variable [Module.Free R E] [Module.Finite R E]

theorem clears_of_bound (h : A.Separates) {s : ℕ} (hs : A.index ≤ 2^s) : A.Clears s := by
  obtain ⟨t,_,ht,_,hc,_⟩ := A.exists_index h
  rw [index,ht] at hs
  have hle : t ≤ s := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hs
  exact (multiples_antitone hle).trans hc

theorem topOrder_mul_index (h : A.Separates) {s : ℕ} (hs : A.Clears s) :
    A.topOrder s * A.index = 2^(s * finrank R E) := by
  obtain ⟨S⟩ := A.exists_translates h
  have he : (multiples A.Enlargement s).toAddSubgroup ≤ A.embedding.range.toAddSubgroup := hs
  rw [topOrder,index,AddSubgroup.relIndex_mul_index he,multiples_index S.basis.dualBasis.equivFun,Fintype.card_fin]

theorem log_topOrder (h : A.Separates) {s : ℕ} (hs : A.Clears s) (k : ℝ) :
    Real.log (A.topOrder s) / Real.log k = digits k s * finrank R E - Real.log A.index / Real.log k := by
  have he := A.topOrder_mul_index h hs
  have ht : 0 < A.topOrder s * A.index := he.symm ▸ pow_pos (by decide) _
  have htop : (A.topOrder s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h => ht.ne' (by rw [h,zero_mul]))
  have hi : (A.index : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h => ht.ne' (by rw [h,mul_zero]))
  have hl := congrArg (fun n : ℕ => Real.log (n : ℝ)) he
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Real.log_mul htop hi,Real.log_pow] at hl
  rw [show Real.log (A.topOrder s) = (s:ℝ)*finrank R E*Real.log 2 - Real.log A.index by linarith only [hl]]
  unfold digits
  ring

theorem log_index_nonneg (h : A.Separates) {k : ℝ} (hk : 1 < k) : 0 ≤ Real.log A.index / Real.log k := by
  obtain ⟨t,_,ht,_⟩ := A.exists_index h
  rw [index,ht,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))) (Real.log_pos hk).le

end Action

end
end ZilberPink.DyadicOrbit
