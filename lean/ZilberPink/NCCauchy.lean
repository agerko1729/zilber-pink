import Mathlib.Algebra.QuadraticDiscriminant
import ZilberPink.NCEnergy

/-!
# Weighted Cauchy inequality for adjacent Hodge layers

Orthogonality restricts the linear term at step p to the
component at p − 1. Summing positive energies on these
layers gives a quadratic discriminant bound.
-/

namespace ZilberPink.Coordinates.FixedPart

open Matrix FiniteMonodromy

variable {r : ℕ} {w p q : ℤ} {a : Fin r → ℤ} {B : Mat r}
    {Q : Matrix (Fin r) (Fin r) ℚ} {u v : Vec r}

theorem cross_component (hB : Polarized w a Q B) (hu : u ∈ piece a B q) (v : Vec r) (p : ℤ) :
    cross w p Q v u = cross w p Q (hodgeComponent a B v q) u := by
  have he := orthogonal_of_absent hB hu (u := v - hodgeComponent a B v q) (by
    intro i hi
    rw [mulVec_sub, Pi.sub_apply, hodgeComponent, mulVec_mulVec,
      B.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hB.basis), one_mulVec, if_pos hi, sub_self])
  simp only [pairing_eq_dotProduct, star_sub, mulVec_sub, sub_dotProduct, dotProduct_sub, sub_eq_zero] at he
  simp only [← pairing_eq_dotProduct] at he
  simp only [cross, LinearMap.coe_mk, AddHom.coe_mk, he.1, he.2]

theorem cross_smul (w p : ℤ) (Q : Matrix (Fin r) (Fin r) ℚ) (c : ℂ) (v u : Vec r) :
    cross w p Q (c • v) u = star c * cross w p Q v u := by
  simp only [cross, LinearMap.coe_mk, AddHom.coe_mk, pairing_eq_dotProduct, star_smul,
    mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, star_mul']
  ring

private theorem quadratic_nonneg (hB : Polarized w a Q B) (hu : u ∈ piece a B (p - 1))
    (v : Vec r) (μ : ℝ) (z : ℂ) :
    0 ≤ ‖z‖ ^ 2 * energy w (p - 1) Q u + μ ^ 2 * energy w (p - 1) Q (hodgeComponent a B v (p - 1)) +
      (z * ((μ : ℂ) * cross w p Q v u)).re := by
  let x := hodgeComponent a B v (p - 1)
  have hx : x ∈ piece a B (p - 1) := hodgeComponent_mem ..
  have hk : z • u - (μ : ℂ) • x ∈ piece a B (p - 1) := by
    apply (mem_columns hB.basis _ _).mpr
    intro i hi
    rw [mulVec_sub, Pi.sub_apply, (mem_columns hB.basis _ _).mp (columns_smul hu z) i hi,
      (mem_columns hB.basis _ _).mp (columns_smul hx (μ : ℂ)) i hi, sub_self]
  have he := energy_sub w p Q (z • u) ((μ : ℂ) • x)
  rw [energy_neg_pred w p, energy_neg_pred w p, energy_neg_pred w p, energy_smul, energy_smul,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, map_smul, cross_smul, Complex.star_def,
    Complex.conj_ofReal, smul_eq_mul] at he
  rw [cross_component hB hu v p]
  linarith only [he, energy_nonneg hB hk]

private theorem complex_discrim {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) {C : ℂ}
    (h : ∀ z : ℂ, 0 ≤ ‖z‖ ^ 2 * B + A + (z * C).re) : ‖C‖ ^ 2 ≤ 4 * A * B := by
  by_cases hc : C = 0
  · rw [hc, norm_zero, zero_pow two_ne_zero]
    positivity
  have hp : 0 < ‖C‖ ^ 2 := pow_pos (norm_pos_iff.mpr hc) _
  have hf (t : ℝ) : 0 ≤ (‖C‖ ^ 2 * B) * (t * t) + ‖C‖ ^ 2 * t + A := by
    have hh := h ((t : ℂ) * star C)
    rw [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_assoc (t : ℂ),
      mul_comm (star C) C, Complex.star_def, Complex.mul_conj, ← Complex.sq_norm, ← Complex.ofReal_mul,
      Complex.ofReal_re] at hh
    nlinarith only [hh]
  have hd := discrim_le_zero hf
  unfold discrim at hd
  apply le_of_mul_le_mul_left _ hp
  nlinarith only [hd]

theorem weighted_cross_bound (hB : Polarized w a Q B) (E : Finset ℤ) (μ : ℤ → ℝ)
    (v : Vec r) (g : ℤ → Vec r) (hg : ∀ p ∈ E, g p ∈ piece a B (p - 1)) :
    ‖∑ p ∈ E, (μ p : ℂ) * cross w p Q v (g p)‖ ^ 2 ≤
      4 * (∑ p ∈ E, μ p ^ 2 * energy w (p - 1) Q (hodgeComponent a B v (p - 1))) *
        ∑ p ∈ E, energy w (p - 1) Q (g p) := by
  apply complex_discrim
  · exact Finset.sum_nonneg fun p _ => mul_nonneg (sq_nonneg _) (energy_nonneg hB (hodgeComponent_mem ..))
  · exact Finset.sum_nonneg fun p hp => energy_nonneg hB (hg p hp)
  intro z
  simp only [Finset.mul_sum, Complex.re_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_nonneg fun p hp => quadratic_nonneg hB (hg p hp) v (μ p) z

/-- For nonnegative weights one can put one copy of the weight in each energy sum. -/
theorem nonneg_weighted_cross_bound (hB : Polarized w a Q B) (E : Finset ℤ) (μ : ℤ → ℝ)
    (hμ : ∀ p ∈ E, 0 ≤ μ p) (v : Vec r) (g : ℤ → Vec r) (hg : ∀ p ∈ E, g p ∈ piece a B (p - 1)) :
    ‖∑ p ∈ E, (μ p : ℂ) * cross w p Q v (g p)‖ ^ 2 ≤
      4 * (∑ p ∈ E, μ p * energy w (p - 1) Q (hodgeComponent a B v (p - 1))) *
        ∑ p ∈ E, μ p * energy w (p - 1) Q (g p) := by
  apply complex_discrim
  · exact Finset.sum_nonneg fun p hp => mul_nonneg (hμ p hp) (energy_nonneg hB (hodgeComponent_mem ..))
  · exact Finset.sum_nonneg fun p hp => mul_nonneg (hμ p hp) (energy_nonneg hB (hg p hp))
  intro z
  simp only [Finset.mul_sum, Complex.re_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_nonneg
  intro p hp
  have h := mul_nonneg (hμ p hp) (quadratic_nonneg hB (hg p hp) v 1 z)
  simp only [one_pow, Complex.ofReal_one, one_mul, mul_add] at h
  rw [mul_left_comm z, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    mul_left_comm (‖z‖ ^ 2)]
  exact h

end ZilberPink.Coordinates.FixedPart
