import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Degree and Mahler measure of integral polynomials

Their sum in logarithmic units is additive on products
of nonzero integer polynomials.
-/

namespace ZilberPink.Precision.LineApprox

open Polynomial
noncomputable section

abbrev poly (f : Polynomial ℤ) := f.map (Int.castRingHom ℂ)

def size (f : Polynomial ℤ) : ℝ := f.natDegree + (poly f).logMahlerMeasure

variable {f q : Polynomial ℤ}

theorem int_norm {n : ℤ} (hn : n ≠ 0) : 1 ≤ ‖(n:ℂ)‖ := by
  rw [Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs hn

theorem poly_ne (hf : f ≠ 0) : poly f ≠ 0 :=
  Polynomial.map_ne_zero_iff (Int.castRingHom ℂ).injective_int |>.mpr hf

theorem degree_poly (f : Polynomial ℤ) : (poly f).natDegree = f.natDegree :=
  Polynomial.natDegree_map_eq_of_injective (Int.castRingHom ℂ).injective_int f

theorem one_le_lc (hf : f ≠ 0) : 1 ≤ ‖(poly f).leadingCoeff‖ := by
  unfold poly
  rw [leadingCoeff_map_of_injective (Int.castRingHom ℂ).injective_int]
  exact int_norm (leadingCoeff_ne_zero.mpr hf)

theorem mahler_nonneg (hf : f ≠ 0) : 0 ≤ (poly f).logMahlerMeasure := by
  rw [logMahlerMeasure_eq_log_MahlerMeasure]
  exact Real.log_nonneg ((one_le_lc hf).trans (poly f).leadingCoeff_le_mahlerMeasure)

theorem degree_le_size (hf : f ≠ 0) : (f.natDegree:ℝ) ≤ size f := le_add_of_nonneg_right (mahler_nonneg hf)

theorem size_nonneg (hf : f ≠ 0) : 0 ≤ size f := (Nat.cast_nonneg _).trans (degree_le_size hf)

theorem size_mul (hf : f ≠ 0) (hq : q ≠ 0) : size (f*q) = size f + size q := by
  unfold size poly
  rw [natDegree_mul hf hq,Nat.cast_add,Polynomial.map_mul,
    logMahlerMeasure_mul_eq_add_logMahlerMeasure (mul_ne_zero (poly_ne hf) (poly_ne hq))]
  ring

theorem poly_separable (hf : Irreducible f) (hd : f.natDegree ≠ 0) : (poly f).Separable := by
  have hi : Irreducible (f.map (algebraMap ℤ ℚ)) :=
    (hf.isPrimitive hd).irreducible_iff_irreducible_map_fraction_map.mp hf
  have he := hi.separable.map (f := algebraMap ℚ ℂ)
  rw [Polynomial.map_map] at he
  rwa [Subsingleton.elim ((algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ)) (Int.castRingHom ℂ)] at he

theorem coeff_le_exp (hf : f ≠ 0) (i : ℕ) : ‖(poly f).coeff i‖ ≤ Real.exp (size f) := by
  have h := (poly f).norm_coeff_le_choose_mul_mahlerMeasure i
  rw [degree_poly] at h
  refine h.trans ?_
  unfold size
  rw [Real.exp_add,logMahlerMeasure_eq_log_MahlerMeasure,
    Real.exp_log (mahlerMeasure_pos_of_ne_zero (poly_ne hf))]
  apply mul_le_mul_of_nonneg_right _ (mahlerMeasure_pos_of_ne_zero (poly_ne hf)).le
  have he : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  calc
    _ ≤ (2:ℝ)^f.natDegree := by exact_mod_cast Nat.choose_le_two_pow f.natDegree i
    _ ≤ (Real.exp 1)^f.natDegree := pow_le_pow_left₀ (by positivity) he _
    _ = _ := by rw [← Real.exp_nat_mul,mul_one]

end
end ZilberPink.Precision.LineApprox
