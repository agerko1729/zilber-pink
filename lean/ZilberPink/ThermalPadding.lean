import ZilberPink.ThermalChain
import Mathlib.Algebra.Order.Floor.Semiring

namespace ZilberPink.Thermal

open Set Function Filter
open scoped Topology
noncomputable section

namespace Box
variable {I J : Type*} [Fintype I] [Fintype J]

def bits (d n : ℕ) := ⌈((n:ℝ)+1) * (Real.log d / Real.log 2)⌉₊

theorem fits_bits {d : ℕ} (hd : 0 < d) (n : ℕ) : d^(n+1) ≤ 2^(bits d n) := by
  have he := Nat.le_ceil (((n:ℝ)+1) * (Real.log d / Real.log 2))
  have hl : 0 < Real.log 2 := by positivity
  change _ ≤ (bits d n:ℝ) at he
  rw [← mul_div_assoc,div_le_iff₀ hl] at he
  have ht : (d:ℝ)^(n+1) ≤ (2:ℝ)^(bits d n) := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_pow,
      Nat.cast_add,Nat.cast_one]
    exact he
  exact_mod_cast ht

theorem limit_bits {d : ℕ} (hd : 0 < d) :
    Tendsto (fun n : ℕ => (bits d n:ℝ)/(n+1)) atTop (𝓝 (Real.log d/Real.log 2)) := by
  let x := Real.log d/Real.log 2
  have hx : 0 ≤ x := div_nonneg (Real.log_nonneg (by exact_mod_cast hd)) (by positivity)
  have ht : Tendsto (fun n : ℕ => (1:ℝ)/(n+1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hm := ht.const_add x
  rw [add_zero] at hm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hm (fun n => ?_) (fun n => ?_)
  · have hn : 0 < (n:ℝ)+1 := by positivity
    exact (le_div_iff₀ hn).mpr (by rw [mul_comm];exact Nat.le_ceil _)
  · have hn : 0 < (n:ℝ)+1 := by positivity
    have hu := (Nat.ceil_lt_add_one (mul_nonneg hn.le hx)).le
    change (bits d n:ℝ) ≤ _ at hu
    rw [div_le_iff₀ hn,add_mul,div_mul_cancel₀ _ hn.ne',mul_comm x]
    exact hu

def countBits (d : I → ℕ) (n : ℕ) := ∑ i, bits (d i) n

theorem limit_countBits {d : I → ℕ} (hd : ∀ i, 0 < d i) :
    Tendsto (fun n : ℕ => (countBits d n:ℝ)/(n+1)) atTop (𝓝 (Real.log (∏ i, (d i:ℝ))/Real.log 2)) := by
  rw [Real.log_prod (fun i _ => Nat.cast_ne_zero.mpr (hd i).ne')]
  simp only [countBits,Nat.cast_sum,div_eq_mul_inv,Finset.sum_mul]
  simpa only [div_eq_mul_inv] using tendsto_finsetSum Finset.univ fun i _ => limit_bits (hd i)

def balanced (l : I → ℕ) (r : J → ℕ) (n : ℕ) := max (countBits l n) (countBits r n)

/-- Both sides are padded to the maximum count plus one. The extra
constant bit also covers the degenerate case of unit dimension. -/
theorem limit_balanced {l : I → ℕ} {r : J → ℕ} (hl : ∀ i, 0 < l i) (hr : ∀ i, 0 < r i)
    (he : ∏ i, l i = ∏ j, r j) :
    Tendsto (fun n : ℕ => ((balanced l r n:ℝ)+1)/(n+1)) atTop (𝓝 (Real.log (∏ i, (l i:ℝ))/Real.log 2)) := by
  have hp : ∏ i, (l i:ℝ) = ∏ j, (r j:ℝ) := by exact_mod_cast he
  have ht : Tendsto (fun n : ℕ => (1:ℝ)/(n+1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h := ((limit_countBits hl).max (limit_countBits hr)).add ht
  rw [← hp,max_self,add_zero] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  have hn : 0 ≤ (n:ℝ)+1 := by positivity
  dsimp only [balanced]
  rw [Nat.cast_max,add_div]
  rcases le_total (countBits l n:ℝ) (countBits r n:ℝ) with h₁ | h₁
  · rw [max_eq_right h₁,max_eq_right (div_le_div_of_nonneg_right h₁ hn)]
  · rw [max_eq_left h₁,max_eq_left (div_le_div_of_nonneg_right h₁ hn)]

end Box
end
end ZilberPink.Thermal
