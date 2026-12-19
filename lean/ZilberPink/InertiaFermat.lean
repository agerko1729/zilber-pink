import ZilberPink.ZTSpectral
import Mathlib.LinearAlgebra.Matrix.Charpoly.FiniteField

/-!
# Prime powers preserve the integral trace of a matrix of polynomial growth

The trace is bounded by the rank. A congruence in characteristic
larger than twice the rank therefore implies equality.
-/

namespace ZilberPink.RiemannCover.Inertia

open Energy.Hermitian

variable {r : ℕ} {A : Matrix (Fin r) (Fin r) ℂ} {M : Matrix (Fin r) (Fin r) ℤ}

theorem growth_pow (h : PolynomialGrowth A) (k : ℕ) : PolynomialGrowth (A^k) := by
  intro i j
  obtain ⟨C,N,hC⟩ := h i j
  refine ⟨|C| * (1+(k:ℝ))^N,N,fun n => ?_⟩
  rw [← pow_mul,mul_assoc,← mul_pow]
  refine (hC (k*n)).trans (mul_le_mul (le_abs_self _) ?_ (by positivity) (abs_nonneg _))
  refine pow_le_pow_left₀ (by positivity) ?_ N
  rw [Nat.cast_mul]
  linarith [Nat.cast_nonneg (α := ℝ) n,Nat.cast_nonneg (α := ℝ) k]

theorem trace_bound (h : PolynomialGrowth (M.map (Int.castRingHom ℂ))) (n : ℕ) :
    |(M^n).trace| ≤ (r : ℤ) := by
  have ht := (growth_pow h n).trace_bound
  rw [← Matrix.map_pow,← AddMonoidHom.map_trace] at ht
  change ‖((M^n).trace : ℂ)‖ ≤ (r:ℝ) at ht
  rw [Complex.norm_intCast] at ht
  exact_mod_cast ht

private theorem prime_congruence (M : Matrix (Fin r) (Fin r) ℤ) {p : ℕ} (hp : p.Prime) :
    (p:ℤ) ∣ M.trace - (M^p).trace := by
  letI : Fact p.Prime := ⟨hp⟩
  apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mp
  change (Int.castRingHom (ZMod p)) (M^p).trace = (Int.castRingHom (ZMod p)) M.trace
  rw [AddMonoidHom.map_trace,AddMonoidHom.map_trace,Matrix.map_pow,ZMod.trace_pow_card,ZMod.pow_card]

def modulus (r : ℕ) := 2 * (2*r).factorial

theorem modulus_pos (r : ℕ) : 1 < modulus r := by
  unfold modulus
  have := Nat.factorial_pos (2*r)
  omega

theorem trace_pow (h : PolynomialGrowth (M.map (Int.castRingHom ℂ))) (k : ℕ)
    (hc : k.Coprime (modulus r)) : (M^k).trace = M.trace := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases he : k = 1
    · simp [he]
    have hn : k ≠ 0 := by
      intro he
      have := modulus_pos r
      simp [he] at hc
      omega
    obtain ⟨p,hp,j,rfl⟩ := Nat.exists_prime_and_dvd he
    have hl : j < p*j := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero (right_ne_zero_of_mul hn)) hp.one_lt
    have hh := ih j hl (hc.of_dvd_left (dvd_mul_left _ _))
    have hbig : 2*r < p := by
      by_contra hb
      have hdiv : p ∣ modulus r := (Nat.dvd_factorial hp.pos (not_lt.mp hb)).trans (dvd_mul_left _ _)
      have hx := (hc.of_dvd_left (dvd_mul_right p j)).of_dvd_right hdiv
      exact hp.ne_one (by simpa using hx)
    have hd := prime_congruence (M^j) hp
    rw [← pow_mul,mul_comm j p] at hd
    have ha := trace_bound h j
    have hb := trace_bound h (p*j)
    have ht : |(M^j).trace - (M^(p*j)).trace| < (p:ℤ) :=
      (abs_sub _ _).trans_lt (by omega)
    exact (sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hd ht)).symm.trans hh

end ZilberPink.RiemannCover.Inertia
