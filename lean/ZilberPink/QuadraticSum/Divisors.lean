import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The subpower bound for the divisor function

For large primes the bound on a single factor needs no constant.
Absorb the finitely many small primes into a constant depending
only on the exponent.
-/

namespace ZilberPink

open Finset Filter
noncomputable section

private theorem successor_pow (k : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, (n+1)^k ≤ C*2^n := by
  obtain ⟨D,hD⟩ := (tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1:ℝ)<2)).bddAbove_range
  obtain ⟨C,hC⟩ := exists_nat_ge (max 1 (2*D))
  refine ⟨C,by exact_mod_cast (le_max_left _ _).trans hC,fun n => ?_⟩
  have h := (div_le_iff₀ (by positivity : (0:ℝ)<2^(n+1))).mp (hD (Set.mem_range_self (n+1)))
  have hd := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hC) (by positivity : (0:ℝ)≤2^n)
  rw [pow_succ] at h
  exact_mod_cast (show ((n+1:ℕ):ℝ)^k ≤ (C:ℝ)*2^n by linarith only [h,hd])

theorem divisor_pow_bound (k : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 0 < n → n.divisors.card^k ≤ C*n := by
  obtain ⟨A,hA,h⟩ := successor_pow k
  let b (p : ℕ) := if p < 2^k then A else 1
  have hp (p e : ℕ) (hh : 2 ≤ p) : (e+1)^k ≤ b p * p^e := by
    by_cases he : p < 2^k
    · simp only [b,if_pos he]
      exact (h e).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh _))
    simp only [b,if_neg he,one_mul]
    calc
      _ ≤ (2^e)^k := Nat.pow_le_pow_left (show e+1 ≤ 2^e from Nat.lt_two_pow_self) k
      _ = (2^k)^e := by rw [←pow_mul,←pow_mul,mul_comm]
      _ ≤ _ := Nat.pow_le_pow_left (le_of_not_gt he) _
  refine ⟨A^(2^k),by positivity,fun n hn => ?_⟩
  have hb : (∏ p ∈ n.primeFactors, b p) ≤ A^(2^k) := by
    unfold b
    rw [←prod_filter,prod_const]
    apply pow_le_pow_right₀ hA
    simpa only [card_range] using card_le_card
      (show n.primeFactors.filter (fun p => p < 2^k) ⊆ range (2^k) from
        fun p h => mem_range.mpr (mem_filter.mp h).2)
  rw [Nat.card_divisors hn.ne',←prod_pow]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, b p * p^n.factorization p :=
      prod_le_prod' fun p h' => hp p _ (Nat.prime_of_mem_primeFactors h').two_le
    _ = (∏ p ∈ n.primeFactors, b p)*n := by
      rw [prod_mul_distrib,show (∏ p ∈ n.primeFactors, p^n.factorization p) = n from
        Nat.prod_factorization_pow_eq_self hn.ne']
    _ ≤ _ := Nat.mul_le_mul_right _ hb

theorem divisor_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, (n.divisors.card:ℝ) ≤ C*(n:ℝ)^ε := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1/ε)
  have hk' : 0 < k := Nat.cast_pos.mp ((one_div_pos.mpr hε).trans hk)
  obtain ⟨C,hC,h⟩ := divisor_pow_bound k
  have hc : (1:ℝ) ≤ C := by exact_mod_cast hC
  refine ⟨C,hc,fun n => ?_⟩
  by_cases hn : n = 0
  · simp [hn,Real.zero_rpow hε.ne']
  have hd : (1:ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn)
  have he : 1 ≤ ε*(k:ℝ) := by rw [mul_comm];exact ((div_lt_iff₀ hε).mp hk).le
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) hk'.ne').mp
  calc
    _ ≤ (C:ℝ)*n := by exact_mod_cast h n (Nat.pos_of_ne_zero hn)
    _ ≤ (C:ℝ)^k * (n:ℝ)^(ε*(k:ℝ)) := by
      exact mul_le_mul (le_self_pow₀ hc hk'.ne') (by simpa using Real.rpow_le_rpow_of_exponent_le hd he)
        (by positivity) (by positivity)
    _ = _ := by rw [mul_pow,Real.rpow_mul_natCast (by positivity)]

end
end ZilberPink
