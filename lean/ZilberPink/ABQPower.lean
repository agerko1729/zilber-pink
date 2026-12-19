import ZilberPink.ABGOrbit
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic.Ring

/-!
# Powers of matrices congruent to the identity modulo four

The odd part of a positive power preserves the linear term
modulo two. Each doubling removes one more digit.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]

private theorem odd_power {S : Type} [CommRing S] (X : S) (m : ℕ) :
    ∃ P, (1+4*X)^(2*m+1) = 1+4*(X+2*P) := by
  induction m with
  | zero => exact ⟨0,by simp⟩
  | succ m ih =>
    obtain ⟨P,hP⟩ := ih
    refine ⟨P+(1+4*(X+2*P))*(X+2*X^2),?_⟩
    rw [show 2*(m+1)+1 = (2*m+1)+2 by omega,pow_add,hP]
    ring

private theorem any_power {S : Type} [CommRing S] (X : S) (m : ℕ) (hm : 0 < m) :
    ∃ (s : ℕ) (P : S), 2^s ≤ m ∧ (1+4*X)^m = 1+2^(s+2)*(X+2*P) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    let n := m / 2
    rcases (show m = 2*n+1 ∨ m = n*2 by omega) with he | he
    · obtain ⟨P,hP⟩ := odd_power X n
      exact ⟨0,P,hm,by rw [he,hP]; ring⟩
    obtain ⟨s,P,hs,hP⟩ := ih n (by omega) (by omega)
    refine ⟨s+1,P+2^s*(X+2*P)^2,?_,?_⟩
    · rw [he,pow_succ]
      exact Nat.mul_le_mul_right _ hs
    rw [he,pow_mul,hP]
    ring

theorem power_expansion {S : Type} [Ring S] [Algebra R S] (T : S) {m : ℕ} (hm : 0 < m) :
    ∃ (s : ℕ) (P : Polynomial R), 2^s ≤ m ∧
      (1+(4:R) • T)^m = 1+((2:R)^(s+2)) • (T+(2:R) • Polynomial.aeval T P) := by
  obtain ⟨s,P,hs,hP⟩ := any_power (Polynomial.X : Polynomial R) m hm
  refine ⟨s,P,hs,?_⟩
  simpa only [map_pow,map_add,map_mul,map_one,map_ofNat,Polynomial.aeval_X,Algebra.smul_def] using
    congrArg (Polynomial.aeval T) hP

end
end ZilberPink.DyadicOrbit
