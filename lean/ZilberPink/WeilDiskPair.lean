import ZilberPink.ACIDual

/-!
# A quadratic bound for paired Weil forms

The gap in the sum of a vector's squared length and that of its central
Weil dual is itself a squared length. Testing the comparison on two
perturbations of their difference gives a second-order bound.
-/

namespace ZilberPink.Coordinates.DiskMetric

open Matrix
open scoped ComplexOrder

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {B C : Mat r}

private noncomputable def coeff (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ)
    (B : Mat r) (u v : Vec r) := (star u ⬝ᵥ (weilForm w a Q B).mulVec v).re

private theorem coeff_swap (hB : Polarized w a Q B) (u v : Vec r) :
    coeff w a Q B u v = coeff w a Q B v u := by
  have hh : (weilForm w a Q B).IsHermitian := (weil_posDef hB).1
  unfold coeff
  rw [star_dotProduct,star_mulVec,hh.eq,← dotProduct_mulVec]
  rfl

private theorem coeff_eq {u : Vec r} (hu : star u = u) (v : Vec r) :
    coeff w a Q B u v = (pairing Q (dual w a B v) u).re := by
  simp only [coeff,hu,weilForm,← mulVec_mulVec,dotProduct_transpose_mulVec,dual,pairing_eq_dotProduct]

private theorem coeff_dual (hB : Polarized w a Q B) {u : Vec r} (hu : star u = u) (v : Vec r) :
    coeff w a Q B u (dual w a B v) = (pairing Q u v).re := by
  rw [coeff_eq hu,dual,dual,mulVec_mulVec,← torusOperator_mul w a B hB.basis,Complex.I_mul_I,
    show (-1:ℂ) = ((-1:ℝ):ℂ) by norm_num,torusOperator_real w a B hB.basis (-1) (by norm_num),
    smul_mulVec,one_mulVec]
  apply congrArg Complex.re
  unfold pairing
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.smul_apply,smul_eq_mul]
  rw [hB.parity i j]
  push_cast
  ac_rfl

private theorem sq_line (hB : Polarized w a Q B) (s t : Vec r) (x : ℝ) :
    sq w a Q B (s - (x : ℂ) • t) =
      sq w a Q B s - 2*x * coeff w a Q B s t + x^2 * sq w a Q B t := by
  have h := coeff_swap hB t s
  unfold coeff at h
  simp only [sq, MetricCompact.quadratic, coeff, star_sub, star_smul,
    sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, mulVec_sub,
    mulVec_smul, smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.star_def,
    Complex.conj_ofReal, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, h]
  ring

private theorem line_real {s t : Vec r} (hs : star s = s) (ht : star t = t) (x : ℝ) :
    star (s - (x : ℂ) • t) = s - (x : ℂ) • t := by
  simp only [star_sub, star_smul, hs, ht, Complex.star_def, Complex.conj_ofReal]

theorem paired_lower (hB : Polarized w a Q B) (hC : Polarized w a Q C)
    (v : Vec r) (hv : star v = v) :
    2 * sq w a Q B v ≤ sq w a Q C v + sq w a Q C (dual w a B v) := by
  let s := dual w a C v
  let t := dual w a B v
  have hx : coeff w a Q C s t = sq w a Q B v := (coeff_swap hC s t).trans
    ((coeff_dual hC (dual_real hB hv) v).trans (coeff_eq hv v).symm)
  have hh := sq_nonneg hC (s - ((1 : ℝ) : ℂ) • t)
  rw [sq_line hC, hx, show sq w a Q C s = _ from sq_dual hC hv] at hh
  change _ ≤ _ + sq w a Q C t
  linarith only [hh]

theorem paired_quadratic (hB : Polarized w a Q B) (hC : Polarized w a Q C)
    {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1/4)
    (h : ∀ v, star v = v → sq w a Q C v ≤ (1+δ) * sq w a Q B v)
    (v : Vec r) (hv : star v = v) :
    sq w a Q C v + sq w a Q C (dual w a B v) ≤ (2+2*δ^2) * sq w a Q B v := by
  have hl (v : Vec r) (hv : star v = v) : (1-δ) * sq w a Q B v ≤ sq w a Q C v := by
    have hh := h _ (dual_real hB hv)
    rw [sq_dual hB hv] at hh
    linarith only [hh, paired_lower hB hC v hv]
  let s := dual w a C v
  let t := dual w a B v
  have hs : star s = s := dual_real hC hv
  have ht : star t = t := dual_real hB hv
  have hx : coeff w a Q C s t = sq w a Q B v := (coeff_swap hC s t).trans
    ((coeff_dual hC ht v).trans (coeff_eq hv v).symm)
  have hy : coeff w a Q B s t = sq w a Q C v := (coeff_dual hB hs v).trans (coeff_eq hv v).symm
  let D := sq w a Q C v + sq w a Q C t - 2*sq w a Q B v
  let A := sq w a Q B s + sq w a Q B v - 2*sq w a Q C v
  have h₀ := hl _ (line_real hs ht 1)
  have h₁ := hl _ (line_real hs ht (1-δ))
  have h₂ := h _ (line_real hs ht (1+δ))
  have ha := sq_nonneg hB (s - ((1 : ℝ) : ℂ) • t)
  simp only [sq_line hC, sq_line hB, hx, hy, show sq w a Q C s = _ from sq_dual hC hv,
    show sq w a Q B t = _ from sq_dual hB hv] at h₀ h₁ h₂ ha
  have hA : 0 ≤ A := by dsimp only [A]; linarith only [ha]
  have hb : 3/4*A ≤ D := by
    have hh := mul_le_mul_of_nonneg_right hd' hA
    dsimp only [A,D] at hh ⊢
    linarith only [h₀,hh]
  have he : 2*D ≤ A + δ^2 * sq w a Q B v := by
    apply (mul_le_mul_iff_right₀ hd).mp
    dsimp only [A,D]
    linarith only [h₁,h₂]
  change _ + sq w a Q C t ≤ _
  dsimp only [D] at hb he
  linarith only [he,hb,hA]

end ZilberPink.Coordinates.DiskMetric
