import ZilberPink.QuadraticSum.Character
import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.ZMod.Basic
import ZilberPink.CMClassPoints

/-!
# Quadratic characters and primitive binary quadratic forms

If the divisor weight of a positive integer is positive, then
every prime outside the divisors of $2m$ occurring to odd
exponent admits a square root of $-m$ modulo that prime.
Remove a square factor and the remaining divisors of $2m$.
The Chinese remainder theorem combines the local roots and
a solution modulo four. Coprimality ensures primitivity.
-/

namespace ZilberPink.QuadraticSum

open Legendre
noncomputable section

private theorem lift_square {m p : ℕ} (h : IsSquare (-(m:ZMod p))) :
    ∃ t : ℤ, (p:ℤ) ∣ t^2+(m:ℤ) := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨t,rfl⟩ := ZMod.intCast_surjective z
  refine ⟨t,(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_⟩
  rw [Int.cast_add,Int.cast_pow,Int.cast_natCast,pow_two,←hz,neg_add_cancel]

private theorem crt {a b m : ℤ} (h : IsCoprime a b)
    (ha : ∃ t : ℤ, a ∣ t^2+m) (hb : ∃ t : ℤ, b ∣ t^2+m) :
    ∃ t : ℤ, a*b ∣ t^2+m := by
  obtain ⟨x,r,hr⟩ := ha
  obtain ⟨y,s,hs⟩ := hb
  obtain ⟨u,v,he⟩ := h
  let t := x+a*u*(y-x)
  have ht : t = y+b*v*(x-y) := by unfold t; linear_combination (y-x)*he
  refine ⟨t,(show IsCoprime a b from ⟨u,v,he⟩).mul_dvd ?_ ?_⟩
  · refine ⟨r + u*(y-x)*(t+x),?_⟩
    unfold t
    linear_combination hr
  refine ⟨s + v*(x-y)*(t+y),?_⟩
  rw [ht]
  linear_combination hs

/-- A coprime leading coefficient with a root of the discriminant
congruence gives a primitive form. -/
theorem primitive_of_root {a m : ℕ} (h : a.Coprime m)
    (hx : ∃ t : ℤ, (4*(a:ℤ)) ∣ t^2+(m:ℤ)) :
    ∃ u v : ℤ, 4*(a:ℤ)*v-u^2=m ∧ CM.Primitive a u v := by
  obtain ⟨u,v,hv⟩ := hx
  have he : 4*(a:ℤ)*v-u^2=m := by linarith only [hv]
  refine ⟨u,v,he,fun p hp ⟨hd,hu,_⟩ => ?_⟩
  have hm : (p:ℤ) ∣ m := by
    rw [←he,pow_two]
    exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd 4) v) (dvd_mul_of_dvd_left hu _)
  have hh : p ∣ a.gcd m := Nat.dvd_gcd (by exact_mod_cast hd) (by exact_mod_cast hm)
  rw [h.gcd_eq_one] at hh
  exact hp.not_dvd_one hh

/-- Strip square factors and allow the remaining factors dividing the
modulus. The congruence is only needed at primes with odd exponent. -/
theorem form_of_split {m : ℕ} (hmod : ∃ t : ℤ, 4 ∣ t^2+(m:ℤ))
    (f : ℕ → ℝ) (hf : ∀ p k n : ℕ, p.Prime → ¬ p ∣ n → f (p^k*n) = f (p^k)*f n)
    (hs : ∀ p k : ℕ, p.Prime → ¬p ∣ 2*m → f (p^(2*k+1)) ≠ 0 → IsSquare (-(m:ZMod p))) :
    ∀ n : ℕ, 0 < n → f n ≠ 0 → ∃ a b c : ℕ, c ∣ 2*m ∧ n=a*b^2*c ∧ a.Coprime (2*m) ∧
      ∃ t : ℤ, (4*(a:ℤ)) ∣ t^2+(m:ℤ) := by
  intro n
  induction n using Nat.recOnPrimePow with
  | zero => simp
  | one =>
    intro _ _
    exact ⟨1,1,1,one_dvd _,by simp,by simp,by simpa using hmod⟩
  | prime_pow_mul n p k hp hpn _ ih =>
    intro hn he
    rw [hf _ _ _ hp hpn] at he
    obtain ⟨a,b,c,hc,heq,ha,ht⟩ := ih (Nat.pos_of_ne_zero (by intro hz; simp [hz] at hn))
      (right_ne_zero_of_mul he)
    have hpa : p.Coprime a := hp.coprime_iff_not_dvd.mpr fun h =>
      hpn (heq.symm ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _)
    have hpc : p.Coprime c := hp.coprime_iff_not_dvd.mpr fun h =>
      hpn (heq.symm ▸ dvd_mul_of_dvd_right h _)
    obtain ⟨r,hr | hr⟩ : ∃ r : ℕ, k = 2*r ∨ k = 2*r+1 := ⟨k/2,by omega⟩
    · refine ⟨a,p^r*b,c,hc,?_,ha,ht⟩
      rw [heq,hr,pow_mul]
      ring
    have hp' : f (p^(2*r+1)) ≠ 0 := hr ▸ left_ne_zero_of_mul he
    by_cases hd : p ∣ 2*m
    · refine ⟨a,p^r*b,p*c,hpc.mul_dvd_of_dvd_of_dvd hd hc,?_,ha,ht⟩
      rw [heq,hr,pow_succ,pow_mul]
      ring
    have hpd : p.Coprime (2*m) := hp.coprime_iff_not_dvd.mpr hd
    refine ⟨a*p,p^r*b,c,hc,?_,ha.mul_left hpd,?_⟩
    · rw [heq,hr,pow_succ,pow_mul]
      ring
    have htwo : p.Coprime 2 := (Nat.coprime_mul_iff_right.mp hpd).1
    have hfour : p.Coprime 4 := htwo.mul_right htwo
    have hco : IsCoprime (4*(a:ℤ)) (p:ℤ) := by
      exact_mod_cast (hfour.mul_right hpa).symm.isCoprime
    rw [Nat.cast_mul,←mul_assoc]
    exact crt hco ht (lift_square (hs p r hp hd hp'))

end
end ZilberPink.QuadraticSum

namespace ZilberPink.QuadraticSum

noncomputable section

private def arithChi (m : ℕ) : ArithmeticFunction ℝ := ⟨chi m,by simp [chi,symbol]⟩

def divisorWeight (m n : ℕ) : ℝ := ∑ d ∈ n.divisors, chi m d

theorem divisorWeight_mul (m a b : ℕ) (h : a.Coprime b) :
    divisorWeight m (a*b) = divisorWeight m a * divisorWeight m b := by
  have hf : (arithChi m).IsMultiplicative := ⟨chi_one m,fun {_ _} _ => chi_mul m _ _⟩
  have ht := (hf.mul ArithmeticFunction.isMultiplicative_zeta.natCast).2 h
  simp only [ArithmeticFunction.coe_mul_zeta_apply] at ht
  exact ht

theorem divisorWeight_prime (m p k : ℕ) (hp : p.Prime) (h : chi m p = -1) :
    divisorWeight m (p^(2*k+1)) = 0 := by
  unfold divisorWeight
  rw [Nat.sum_divisors_prime_pow hp]
  have he (n : ℕ) : (∑ i ∈ Finset.range (2*n),chi m (p^i)) = 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2*(n+1)=2*n+1+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ,ih,
        pow_succ,chi_mul,h]
      ring
  simpa only [show 2*k+1+1=2*(k+1) by omega] using he (k+1)

end
end ZilberPink.QuadraticSum

namespace ZilberPink.QuadraticSum

/-- Positive weight gives a leading coefficient for a primitive
binary quadratic form of discriminant minus `m` after removing
a square factor and a divisor of the character modulus. -/
theorem form_decomposition {m n : ℕ} (hmod : ∃ t : ℤ, 4 ∣ t^2+(m:ℤ))
    (hn : 0 < n) (h : 0 < ∑ d ∈ n.divisors, chi m d) :
    ∃ a b c : ℕ, c ∣ 8*m ∧ n=a*b^2*c ∧
      ∃ u v : ℤ, 4*(a:ℤ)*v-u^2=m ∧ Legendre.CM.Primitive a u v := by
  have hp (p k j : ℕ) (ht : p.Prime) (he : ¬ p ∣ j) :
      divisorWeight m (p^k*j) = divisorWeight m (p^k)*divisorWeight m j :=
    divisorWeight_mul m _ _ ((ht.coprime_iff_not_dvd.mpr he).pow_left k)
  have hs (p k : ℕ) (ht : p.Prime) (he : ¬p ∣ 2*m) (hw : divisorWeight m (p^(2*k+1)) ≠ 0) :
      IsSquare (-(m:ZMod p)) := by
    apply (chi_prime ht he).mp
    exact (chi_prime_cases ht he).resolve_right (fun hd => hw (divisorWeight_prime m p k ht hd))
  obtain ⟨a,b,c,hc,hv,ha,hr⟩ := form_of_split hmod (divisorWeight m) hp hs n hn h.ne'
  refine ⟨a,b,c,hc.trans ?_,hv,primitive_of_root (Nat.coprime_mul_iff_right.mp ha).2 hr⟩
  exact ⟨4,by ring⟩

end ZilberPink.QuadraticSum
