import Mathlib.NumberTheory.Height.NumberField
import Mathlib.RingTheory.Polynomial.GaussNorm
import ZilberPink.LineApproxSize

/-!
# Products over roots at finite and infinite places

The Gauss norm at a finite place is multiplicative.
At an infinite place the same computation uses
the Mahler measure.
-/

namespace ZilberPink.Precision.LineApprox

open Polynomial
noncomputable section

open NumberField

variable {K : Type} [Field K]

private theorem linear_norm (v : AbsoluteValue K ℝ) (x : K) :
    max (v x) 1 ≤ gaussNorm v 1 (X-C x) := by
  have h (i : ℕ) := le_gaussNorm v (X-C x) (show (0:ℝ) ≤ 1 by positivity) i
  apply max_le
  · simpa using h 0
  · simpa using h 1

private theorem prod_norm (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v) (s : Finset K) :
    ∏ x ∈ s, max (v x) 1 ≤ gaussNorm v 1 (∏ x ∈ s, (X-C x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty,Finset.prod_empty,← C_1,gaussNorm_C,map_one]
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx,Finset.prod_insert hx,gaussNorm_mul hv zero_lt_one]
    exact mul_le_mul (linear_norm v x) ih (by positivity) (gaussNorm_nonneg _ _ (by positivity))

variable {f : Polynomial ℤ} {s : Finset K}
    (hf : f.map (Int.castRingHom K) = C (f.leadingCoeff:K) * ∏ x ∈ s, (X-C x))
include hf

theorem finite_product [NumberField K] (w : FinitePlace K) :
    w (f.leadingCoeff:K) * ∏ x ∈ s, max (w x) 1 ≤ 1 := by
  have hw : IsNonarchimedean w.val := w.add_le
  obtain ⟨i,he⟩ := exists_eq_gaussNorm w.val 1 (f.map (Int.castRingHom K))
  have hn : gaussNorm w.val 1 (f.map (Int.castRingHom K)) ≤ 1 := by
    rw [he,coeff_map,one_pow,mul_one]
    exact hw.apply_intCast_le_one
  rw [hf,gaussNorm_mul hw zero_lt_one,gaussNorm_C] at hn
  exact (mul_le_mul_of_nonneg_left (prod_norm w.val hw s) (w.val.nonneg _)).trans hn

theorem infinite_product (w : InfinitePlace K) :
    w (f.leadingCoeff:K) * ∏ x ∈ s, max (w x) 1 = (poly f).mahlerMeasure := by
  classical
  let σ := w.embedding
  have he : poly f = C (σ (f.leadingCoeff:K)) * ∏ x ∈ s, (X-C (σ x)) := by
    have hh := congrArg (Polynomial.map σ) hf
    rw [Polynomial.map_map,Subsingleton.elim (σ.comp (Int.castRingHom K)) (Int.castRingHom ℂ)] at hh
    simpa only [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_prod,Polynomial.map_sub,Polynomial.map_X] using hh
  have h (s : Finset K) : (∏ x ∈ s, (X-C (σ x))).mahlerMeasure = ∏ x ∈ s, max (w x) 1 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih =>
      rw [Finset.prod_insert hx,Finset.prod_insert hx,mahlerMeasure_mul,ih]
      congr 1
      rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots,roots_X_sub_C,leadingCoeff_X_sub_C]
      simp [σ,w.norm_embedding_eq,max_comm]
  rw [he,mahlerMeasure_mul,h,mahlerMeasure_const,← w.norm_embedding_eq]

end
end ZilberPink.Precision.LineApprox
