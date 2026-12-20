import ZilberPink.RatioLogSize

/-!
# Derivative data on an integer grid

The first frequency is normalized by a period of the exponential.
The base of the second geometric progression has fixed arithmetic
cost. Its normalized frequency has a varying cost.
-/

namespace ZilberPink.RatioLog

open NumberField
open scoped NumberField
noncomputable section

abbrev Grid (L : ℕ) := Fin L × Fin L

variable {L : ℕ} {K : Type} [Field K]

def freq (β : K) (i : Grid L) := (i.1.val:K) + i.2.val*β

def cell (α β : K) (s r : ℕ) (i : Grid L) := (freq β i)^r * α^(s*i.2.val)

def table (α β : K) (c : Grid L → ℤ) (s r : ℕ) := ∑ i, (c i:K)*cell α β s r i

theorem map_table (σ : K →+* ℂ) (α β : K) (c : Grid L → ℤ) (s r : ℕ) :
    σ (table α β c s r) = table (σ α) (σ β) c s r := by
  simp only [table,cell,freq,map_sum,map_mul,map_add,map_pow,map_natCast,map_intCast]

def RowCost (L k m s r : ℕ) := (2*m+1)*r + k*(s*L)

structure Costs (α β : K) (k m : ℕ) where
  a : ℕ
  b : ℕ
  apos : 0 < a
  bpos : 0 < b
  a_le : a ≤ 2^k
  b_le : b ≤ 2^m
  first : Sized ((a:K)*α) k
  second : Sized ((b:K)*β) m

namespace Costs

variable {α β : K} {k m : ℕ} (C : Costs α β k m)

def denom (L s r : ℕ) := C.b^r * C.a^(s*L)

theorem denom_pos (L s r : ℕ) : 0 < C.denom L s r := mul_pos (pow_pos C.bpos _) (pow_pos C.apos _)

theorem denom_le (L s r : ℕ) : C.denom L s r ≤ 2^RowCost L k m s r := by
  unfold denom RowCost
  rw [pow_add,pow_mul 2 (2*m+1),pow_mul 2 k]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (C.b_le.trans (Nat.pow_le_pow_right (by decide) (by omega))) _)
    (Nat.pow_le_pow_left C.a_le _)

theorem size_freq (hL : L ≤ 2^m) (i : Grid L) : Sized ((C.b:K)*freq β i) (2*m+1) := by
  have h₁ := (Sized.nat (K:=K) C.b_le).mul (Sized.nat (i.1.isLt.le.trans hL))
  have h₂ := (Sized.nat (i.2.isLt.le.trans hL)).mul C.second
  rw [freq,mul_add,mul_left_comm (C.b:K) (i.2.val:K),two_mul]
  exact h₁.add h₂

theorem size_geom (s : ℕ) (i : Grid L) :
    Sized ((C.a:K)^(s*L) * α^(s*i.2.val)) (k*(s*L)) := by
  let t := s*i.2.val
  let u := s*L-t
  have ht : u+t = s*L := Nat.sub_add_cancel (Nat.mul_le_mul_left s i.2.isLt.le)
  change Sized ((C.a:K)^(s*L) * α^t) _
  rw [← ht,pow_add,mul_assoc,← mul_pow,mul_add]
  exact ((Sized.nat C.a_le).pow u).mul (C.first.pow t)

theorem size_cell (hL : L ≤ 2^m) (s r : ℕ) (i : Grid L) :
    Sized ((C.denom L s r:K)*cell α β s r i) (RowCost L k m s r) := by
  rw [denom,cell,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,mul_mul_mul_comm,← mul_pow]
  exact ((C.size_freq hL i).pow r).mul (C.size_geom s i)

theorem size_table (hL : L ≤ 2^m) {c : Grid L → ℤ} {h : ℕ} (hc : ∀ i, |c i| ≤ 2^h) (s r : ℕ) :
    Sized ((C.denom L s r:K)*table α β c s r) (2*m+(h+RowCost L k m s r)) := by
  have hj : Fintype.card (Grid L) ≤ 2^(2*m) := by
    rw [Fintype.card_prod,Fintype.card_fin,two_mul,pow_add]
    exact Nat.mul_le_mul hL hL
  rw [table,Finset.mul_sum]
  refine Sized.sum (fun i => ?_) hj
  rw [mul_left_comm]
  exact (Sized.int (hc i)).mul (C.size_cell hL _ _ _)

end Costs

end
end ZilberPink.RatioLog
