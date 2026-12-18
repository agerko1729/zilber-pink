import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Finsupp.Weight
import Mathlib.Topology.Algebra.MvPolynomial
import ZilberPink.LowPolynomial

/-!
# Differentiating polynomial tests on a parametrized graph

The differential at a point in the graph acts on the velocity of
the parametrization. A common bound on the graph coordinates,
velocities and their Lipschitz constants gives a Lipschitz constant
for every differentiated polynomial test. It depends only on the
degree, coefficient size and number of variables.
-/

namespace ZilberPink.Precision

open MvPolynomial

variable {I : Type*} [Fintype I]

/-- The polynomial differential evaluated at a point and a velocity. -/
noncomputable def polyDiff (f : MvPolynomial I ℂ) (z v : I → ℂ) : ℂ :=
  ∑ i, eval z (pderiv i f) * v i

@[simp] theorem polyDiff_C (c : ℂ) (z v : I → ℂ) : polyDiff (C c) z v = 0 := by
  simp [polyDiff]

@[simp] theorem polyDiff_X (j : I) (z v : I → ℂ) : polyDiff (X j) z v = v j := by
  classical
  unfold polyDiff
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    rw [pderiv_X_of_ne hij.symm, map_zero, zero_mul]
  · simp

theorem polyDiff_add (f h : MvPolynomial I ℂ) (z v : I → ℂ) :
    polyDiff (f + h) z v = polyDiff f z v + polyDiff h z v := by
  simp only [polyDiff, map_add, add_mul, Finset.sum_add_distrib]

theorem polyDiff_mul (f h : MvPolynomial I ℂ) (z v : I → ℂ) :
    polyDiff (f * h) z v = polyDiff f z v * eval z h + eval z f * polyDiff h z v := by
  simp only [polyDiff, pderiv_mul, map_add, map_mul, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem polyDiff_sum {J : Type*} (s : Finset J) (f : J → MvPolynomial I ℂ) (z v : I → ℂ) :
    polyDiff (∑ j ∈ s, f j) z v = ∑ j ∈ s, polyDiff (f j) z v := by
  simp only [polyDiff, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Chain rule along a real parameter, including interval endpoints. -/
theorem hasDerivWithinAt_eval (f : MvPolynomial I ℂ) {z : ℝ → I → ℂ} {v : I → ℂ}
    {s : Set ℝ} {t : ℝ} (hz : ∀ i, HasDerivWithinAt (fun x => z x i) (v i) s t) :
    HasDerivWithinAt (fun x => eval (z x) f) (polyDiff f (z t) v) s t := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    simp only [eval_C, polyDiff_C]
    exact hasDerivWithinAt_const _ _ _
  | add f h hf hh =>
    simp only [map_add, polyDiff_add]
    exact hf.add hh
  | mul_X f j hf =>
    simp only [map_mul, eval_X, polyDiff_mul, polyDiff_X]
    exact hf.mul (hz j)

theorem continuousOn_polyDiff {T : Type*} [TopologicalSpace T] (f : MvPolynomial I ℂ)
    {z v : T → I → ℂ} {s : Set T} (hz : ContinuousOn z s) (hv : ContinuousOn v s) :
    ContinuousOn (fun t => polyDiff f (z t) (v t)) s := by
  apply continuousOn_finsetSum
  intro i _
  exact ((pderiv i f).continuous_eval.comp_continuousOn hz).mul ((continuous_apply i).comp_continuousOn hv)

section Estimates

variable {z w v u : I → ℂ} {t R : ℝ}

private structure Estimate (z w v u : I → ℂ) (t R C : ℝ) (f : MvPolynomial I ℂ) (k : ℕ) : Prop where
  value : ‖eval z f‖ ≤ C * R ^ k
  changeValue : ‖eval z f - eval w f‖ ≤ k * (C * R ^ k) * t
  deriv : ‖polyDiff f z v‖ ≤ k * (C * R ^ k)
  changeDeriv : ‖polyDiff f z v - polyDiff f w u‖ ≤ (k : ℝ) ^ 2 * (C * R ^ k) * t

private theorem product_change (a b c d : ℂ) :
    ‖a * b - c * d‖ ≤ ‖a‖ * ‖b - d‖ + ‖a - c‖ * ‖d‖ := by
  rw [show a * b - c * d = a * (b - d) + (a - c) * d by ring, ← norm_mul, ← norm_mul]
  exact norm_add_le _ _

variable (hr : 1 ≤ R) (ht : 0 ≤ t) (hz : ∀ i, ‖z i‖ ≤ R) (hw : ∀ i, ‖w i‖ ≤ R)
  (hv : ∀ i, ‖v i‖ ≤ R) (hu : ∀ i, ‖u i‖ ≤ R)
  (hzw : ∀ i, ‖z i - w i‖ ≤ R * t) (hvu : ∀ i, ‖v i - u i‖ ≤ R * t)

include hr ht hz hw hv hu hzw hvu

private theorem estimate_mul_X {c : ℝ} (hc : 0 ≤ c) {f : MvPolynomial I ℂ} {k : ℕ}
    (h : Estimate z w v u t R c f k) (j : I) : Estimate z w v u t R c (f * X j) (k + 1) := by
  have hb : 0 ≤ c * R ^ k := by positivity
  have hd : 0 ≤ (k : ℝ) * (c * R ^ k) := by positivity
  constructor
  · rw [map_mul, eval_X, norm_mul, pow_succ, ← mul_assoc]
    exact mul_le_mul h.value (hz j) (norm_nonneg _) hb
  · rw [map_mul, map_mul, eval_X, eval_X, pow_succ, Nat.cast_add, Nat.cast_one]
    apply (product_change _ _ _ _).trans
    calc
      _ ≤ c * R ^ k * (R * t) + ((k : ℝ) * (c * R ^ k) * t) * R :=
        add_le_add (mul_le_mul h.value (hzw j) (norm_nonneg _) hb)
          (mul_le_mul h.changeValue (hw j) (norm_nonneg _) (mul_nonneg hd ht))
      _ = _ := by ring
  · rw [polyDiff_mul, eval_X, polyDiff_X, pow_succ, Nat.cast_add, Nat.cast_one]
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul]
    calc
      _ ≤ ((k : ℝ) * (c * R ^ k)) * R + c * R ^ k * R :=
        add_le_add (mul_le_mul h.deriv (hz j) (norm_nonneg _) hd)
          (mul_le_mul h.value (hv j) (norm_nonneg _) hb)
      _ = _ := by ring
  · simp only [polyDiff_mul, eval_X, polyDiff_X, Nat.cast_add, Nat.cast_one]
    rw [add_sub_add_comm, pow_succ R]
    apply (norm_add_le _ _).trans
    apply (add_le_add (product_change _ _ _ _) (product_change _ _ _ _)).trans
    calc
      _ ≤ ((k : ℝ) * (c * R ^ k) * (R * t) + (k : ℝ) ^ 2 * (c * R ^ k) * t * R) +
          (c * R ^ k * (R * t) + (k : ℝ) * (c * R ^ k) * t * R) :=
        add_le_add
          (add_le_add (mul_le_mul h.deriv (hzw j) (norm_nonneg _) hd)
            (mul_le_mul h.changeDeriv (hw j) (norm_nonneg _) (by positivity)))
          (add_le_add (mul_le_mul h.value (hvu j) (norm_nonneg _) hb)
            (mul_le_mul h.changeValue (hu j) (norm_nonneg _) (mul_nonneg hd ht)))
      _ = _ := by ring

private theorem estimate_monomial (e : I →₀ ℕ) (c : ℂ) :
    Estimate z w v u t R ‖c‖ (monomial e c) e.degree := by
  induction e using Finsupp.induction with
  | zero =>
    change Estimate z w v u t R ‖c‖ (C c) 0
    constructor <;> simp
  | single_add j b e _ _ ih =>
    have hp (m : ℕ) : Estimate z w v u t R ‖c‖ (monomial e c * X j ^ m) (e.degree + m) := by
      induction m with
      | zero => simpa using ih
      | succ m hm =>
        rw [pow_succ, ← mul_assoc, ← Nat.add_assoc]
        exact estimate_mul_X hr ht hz hw hv hu hzw hvu (norm_nonneg _) hm j
    rw [map_add, Finsupp.degree_single, monomial_single_add, mul_comm, Nat.add_comm]
    exact hp b

/-- Two-point Lipschitz estimate. Here `t` can be the distance
between the two parameters, and `v`, `u` their graph velocities. -/
theorem polyDiff_bound {f : MvPolynomial I ℂ} {k : ℕ} {B : ℝ} (hf : f.totalDegree ≤ k)
    (hB : ∀ e, ‖f.coeff e‖ ≤ B) :
    ‖polyDiff f z v - polyDiff f w u‖ ≤ B * ((k : ℝ) + 1) ^ Fintype.card I *
      ((k : ℝ) + 1) ^ 2 * R ^ k * t := by
  have hb : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hm (e : I →₀ ℕ) (he : e ∈ f.support) :
      ‖polyDiff (monomial e (f.coeff e)) z v - polyDiff (monomial e (f.coeff e)) w u‖ ≤
        ((k : ℝ) + 1) ^ 2 * (B * R ^ k) * t := by
    have hd : e.degree ≤ k := (le_totalDegree he).trans hf
    have hd' : (e.degree : ℝ) ≤ k + 1 := by exact_mod_cast hd.trans (Nat.le_succ k)
    apply (estimate_monomial hr ht hz hw hv hu hzw hvu e (f.coeff e)).changeDeriv.trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (pow_le_pow_left₀ (by positivity) hd' 2)
        (mul_le_mul (hB e) (pow_le_pow_right₀ hr hd) (by positivity) hb)
        (by positivity) (by positivity)) ht
  have hc : (f.support.card : ℝ) ≤ ((k : ℝ) + 1) ^ Fintype.card I := by
    exact_mod_cast (support_card_bound f).trans (Nat.pow_le_pow_left (Nat.add_le_add_right hf 1) _)
  rw [f.as_sum, polyDiff_sum, polyDiff_sum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ e ∈ f.support, ((k : ℝ) + 1) ^ 2 * (B * R ^ k) * t := norm_sum_le_of_le _ hm
    _ = (f.support.card : ℝ) * (((k : ℝ) + 1) ^ 2 * (B * R ^ k) * t) := by simp
    _ ≤ ((k : ℝ) + 1) ^ Fintype.card I * (((k : ℝ) + 1) ^ 2 * (B * R ^ k) * t) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by ring

end Estimates

end ZilberPink.Precision
