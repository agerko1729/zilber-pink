import ZilberPink.QuadraticSum.Character
import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.Algebra.Ring.GeomSum

/-!
# Positivity for quadratic Euler products

Group the four factors at an individual prime into the convolution
of two functions. The second is a twist of the first. If both
prime values are negative, the first function vanishes on odd
powers. Otherwise the twisting character can be chosen
nonnegative at this prime. Multiplicativity gives positivity
on all integers.
-/

namespace ZilberPink.QuadraticSum

open Finset ArithmeticFunction
noncomputable section

theorem chi_pow (m p t : ℕ) : chi m (p^t) = (chi m p)^t := by
  induction t with
  | zero => simp [chi_one]
  | succ t ih => rw [pow_succ,chi_mul,ih,pow_succ]

private abbrev A := ArithmeticFunction ℝ
private def c (m : ℕ) : A := ⟨chi m,by simp [chi,symbol]⟩
private def a (m : ℕ) : A := (ArithmeticFunction.zeta:A) * c m

private theorem cmul (m : ℕ) : (c m).IsMultiplicative := ⟨chi_one m,fun _ => chi_mul m _ _⟩
private theorem amul (m : ℕ) : (a m).IsMultiplicative := isMultiplicative_zeta.natCast.mul (cmul m)

private theorem a_apply (m n : ℕ) : a m n = conv 1 (chi m) n := by
  rw [a,ArithmeticFunction.mul_apply]
  apply sum_congr rfl
  intro i hi
  obtain ⟨rfl,hn⟩ := Nat.mem_divisorsAntidiagonal.mp hi
  rw [natCoe_apply,zeta_apply_ne (left_ne_zero_of_mul hn),Nat.cast_one]
  rfl

private theorem a_prime (m : ℕ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    a m (p^k) = ∑ i ∈ range (k+1), chi m p ^ i := by
  rw [a,coe_zeta_mul_apply,Nat.sum_divisors_prime_pow hp]
  exact sum_congr rfl (fun i _ => chi_pow m p i)

private theorem a_prime_pos (m : ℕ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    0 ≤ a m (p^k) ∧ (Even k → 1 ≤ a m (p^k)) := by
  rw [a_prime m hp]
  by_cases h : 0 ≤ chi m p
  · have hh : 1 ≤ ∑ i ∈ range (k+1), chi m p ^ i := by
      simpa only [pow_zero] using single_le_sum (f:=fun i => chi m p ^ i)
        (fun i _ => pow_nonneg h i) (mem_range.mpr (Nat.zero_lt_succ k))
    exact ⟨zero_le_one.trans hh,fun _ => hh⟩
  have hh : chi m p = -1 := by rcases chi_cases m p with h'|h'|h' <;> simp [h'] at h ⊢
  rw [hh,neg_one_geom_sum]
  constructor
  · split <;> norm_num
  intro hk
  rw [if_neg (Nat.not_even_iff_odd.mpr hk.add_one)]

private theorem all_nonneg {g : A} (hg : g.IsMultiplicative)
    (h : ∀ (p : ℕ), p.Prime → ∀ k, 0 ≤ g (p^k)) (n : ℕ) : 0 ≤ g n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => simp [hg]
  | prime_pow p k hp _ => exact h p hp k
  | coprime a b _ _ hab ha hb =>
    rw [hg.2 hab]
    exact mul_nonneg ha hb

theorem conv_chi_nonneg (m n : ℕ) : 0 ≤ conv 1 (chi m) n := by
  rw [←a_apply]
  exact all_nonneg (amul m) (fun p hp k => (a_prime_pos m hp k).1) n

theorem conv_chi_square (m n : ℕ) (hn : 0 < n) : 1 ≤ conv 1 (chi m) (n^2) := by
  rw [←a_apply]
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => simp [amul m]
  | prime_pow p k hp _ =>
    rw [←pow_mul]
    exact (a_prime_pos m hp _).2 (even_two.mul_left k)
  | coprime x y hx hy hxy ihx ihy =>
    rw [mul_pow,(amul m).2 (hxy.pow _ _)]
    exact one_le_mul_of_one_le_of_one_le (ihx (by omega)) (ihy (by omega))

private def b (m k : ℕ) := c k * ((c m).pmul (c k))

private theorem b_apply (m k n : ℕ) : b m k n = chi k n * a m n := by
  rw [b,ArithmeticFunction.mul_apply,a_apply,conv,mul_sum]
  apply sum_congr rfl
  intro i hi
  obtain ⟨rfl,_⟩ := Nat.mem_divisorsAntidiagonal.mp hi
  change chi k i.1 * (chi m i.2 * chi k i.2) = chi k (i.1*i.2) * (1 * chi m i.2)
  rw [chi_mul]
  ring

private theorem b_prime (m k : ℕ) {p : ℕ} (hp : p.Prime) (i : ℕ)
    (h : 0 ≤ chi k p ∨ chi m p = -1) : 0 ≤ b m k (p^i) := by
  rw [b_apply,chi_pow]
  have hh := (a_prime_pos m hp i).1
  rcases h with h|h
  · exact mul_nonneg (pow_nonneg h _) hh
  rcases Nat.even_or_odd i with he|he
  · exact mul_nonneg (he.pow_nonneg _) hh
  rw [a_prime m hp,h,neg_one_geom_sum,if_pos he.add_one,mul_zero]

private theorem local_nonnegative (m k : ℕ) {p : ℕ} (hp : p.Prime) (i : ℕ)
    (h : 0 ≤ chi k p ∨ chi m p = -1) : 0 ≤ (a m * b m k) (p^i) := by
  rw [ArithmeticFunction.mul_apply]
  apply sum_nonneg
  intro v hv
  have hv' := (Nat.mem_divisorsAntidiagonal.mp hv).1
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow hp).mp (show v.2 ∣ p^i by rw [←hv'];exact dvd_mul_left _ _)
  rw [a_apply,hj]
  exact mul_nonneg (conv_chi_nonneg _ _) (b_prime m k hp _ h)

private theorem four_apply (m k n : ℕ) :
    (a m * b m k) n = conv (conv (conv 1 (chi m)) (chi k)) (chi m * chi k) n := by
  rw [b,←mul_assoc]
  change conv (conv (fun x => a m x) (chi k)) (chi m * chi k) n = _
  simp_rw [a_apply]

theorem conv_four_nonneg (m k n : ℕ) :
    0 ≤ conv (conv (conv 1 (chi m)) (chi k)) (chi m * chi k) n := by
  rw [←four_apply]
  have hm : (a m * b m k).IsMultiplicative := (amul m).mul ((cmul k).mul ((cmul m).pmul (cmul k)))
  apply all_nonneg hm _ n
  intro p hp i
  by_cases h : 0 ≤ chi m p
  · have he : a m * b m k = a k * b k m := by
      unfold a b
      rw [pmul_comm (c m) (c k)]
      ac_rfl
    rw [he]
    exact local_nonnegative k m hp i (.inl h)
  have hh : chi m p = -1 := by rcases chi_cases m p with h'|h'|h' <;> simp [h'] at h ⊢
  exact local_nonnegative m k hp i (.inr hh)

end
end ZilberPink.QuadraticSum
