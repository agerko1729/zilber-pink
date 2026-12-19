import ZilberPink.QPSeparated
import ZilberPink.HeightTests

/-!
# Quantitatively separated parameters in affine space

The exponent depends only on the ambient dimension. For
the number-field tests use individual affine logarithmic
heights measured in base two. Separation here concerns
ordinary affine space. A leaf in another ambient space
would additionally need bounds for restrictions of tests.
-/

namespace ZilberPink.Separation

open Filter MvPolynomial HeightBox

def exponent (d : ℕ) : ℕ := 1 + 10 * (2+d)

def Separated {d : ℕ} (y : Fin d → ℂ) : Prop :=
  ∀ᶠ k : ℕ in atTop, ∀ p ∈ forms (Fin d) (k + 2*k^3), p ≠ 0 →
    Real.exp (-((k : ℝ)^exponent d)) ≤ ‖eval y p‖

private theorem cost_bound {k d : ℕ} (hk : 2 ≤ k) (hd : 1 + 3*d ≤ k) :
    cost d (k+2*k^3) ≤ k ^ exponent d := by
  let b := k+2*k^3
  have h₂ : 4 ≤ k^2 := Nat.pow_le_pow_left hk 2
  have h₃ : k ≤ k^3 := by nlinarith
  have h₅ : b+2 ≤ k^5 := calc
    _ ≤ 4 * k^3 := by unfold b; omega
    _ ≤ k^2 * k^3 := Nat.mul_le_mul_right _ h₂
    _ = k^5 := by ring
  let L := (b+2)^(2+d)
  have hl : b + 2 ≤ L := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < b+2) (by omega : 1 ≤ 2+d)
  have hl' : b + 1 ≤ L ^ 2 := by nlinarith
  calc
    _ = b + 1 + d * ((L + 2*b)*b) := rfl
    _ ≤ L ^ 2 + d * ((3*L)*L) := by gcongr <;> omega
    _ = (1 + 3*d) * L^2 := by ring
    _ ≤ k * ((k^5)^(2+d))^2 := Nat.mul_le_mul hd (Nat.pow_le_pow_left (Nat.pow_le_pow_left h₅ _) _)
    _ = _ := by rw [← pow_mul, ← pow_mul, exponent, pow_add, pow_one]; congr 2; ring

theorem exists_separated {d : ℕ} (x : Fin d → ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ y, (∀ i, dist (y i) (x i) < ε) ∧ Separated y := by
  obtain ⟨y,hy,ht⟩ := exists_separated_forms x hε
  obtain ⟨a,ha⟩ := eventually_atTop.mp ht
  refine ⟨y,hy,?_⟩
  filter_upwards [eventually_ge_atTop a, eventually_ge_atTop 2, eventually_ge_atTop (1+3*d)]
    with k hka hk hd p hp hn
  refine le_trans ?_ (ha _ (hka.trans (Nat.le_add_right ..)) p hp hn)
  let B := cost d (k+2*k^3)
  have hb : (B : ℝ) ≤ (k : ℝ)^exponent d := by exact_mod_cast cost_bound hk hd
  rw [Real.exp_neg, inv_pow]
  exact inv_anti₀ (by positivity) ((Precision.two_pow_le_exp B).trans (Real.exp_le_exp.mpr hb))

theorem dense_separated (d : ℕ) : Dense {y : Fin d → ℂ | Separated y} := by
  intro x
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨y,hy,h⟩ := exists_separated x hε
  exact ⟨y,h,by rw [dist_comm]; exact (dist_pi_lt_iff hε).mpr hy⟩

variable {d : ℕ} {y : Fin d → ℂ}

theorem Separated.tests (hy : Separated y) :
    ∀ᶠ k : ℕ in atTop, ∀ p ∈ Precision.tests (Fin d) k, p ≠ 0 →
      Real.exp (-((k : ℝ)^exponent d)) ≤ ‖eval y p‖ :=
  hy.mono fun k hk p hp hn => hk p (Precision.tests_subset _ k hp) hn

theorem Separated.integer (hy : Separated y) :
    ∀ᶠ k : ℕ in atTop, ∀ p : MvPolynomial (Fin d) ℤ, p ≠ 0 → p.totalDegree ≤ k →
      (∀ e, (p.coeff e).natAbs ≤ 2^k) → Real.exp (-((k : ℝ)^exponent d)) ≤ ‖eval₂ (Int.castRingHom ℂ) y p‖ := by
  filter_upwards [hy, eventually_ge_atTop 1] with k hk hk' p hn hd hsize
  have hf := integer_mem_forms hk' hd hsize
  have hp : p.map (Int.castRingHom ℂ) ≠ 0 := by
    intro h
    apply hn
    exact (map_injective _ Int.cast_injective) (h.trans (map_zero _).symm)
  rw [eval₂_eq_eval_map]
  exact hk _ (forms_mono _ (Nat.le_add_right ..) hf) hp

theorem Separated.algebraic_ne (hy : Separated y) {p : MvPolynomial (Fin d) ℂ}
    (hp : ∀ i, IsAlgebraic ℚ (p.coeff i)) (hn : p ≠ 0) : eval y p ≠ 0 := by
  obtain ⟨m,hm⟩ := (exists_forms_iff p).mpr hp
  obtain ⟨k,hk,hkm⟩ := (hy.and (eventually_ge_atTop m)).exists
  exact norm_pos_iff.mp ((Real.exp_pos _).trans_le (hk p (forms_mono _ (hkm.trans (Nat.le_add_right ..)) hm) hn))

end ZilberPink.Separation
