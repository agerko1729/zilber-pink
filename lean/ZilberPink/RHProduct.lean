import ZilberPink.RTHodge
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Differentiating a circle action

For a family already satisfying the circle law, the gauge
equation of the rotated flat connections determines the two
rotation weights, by differentiation of that law.
-/

namespace ZilberPink.Coordinates.HodgeRotation

open Filter
open scoped Matrix.Norms.Elementwise Topology

variable {d r : ℕ} {t : Vec d}

theorem real_derivative_product {U V : Vec d → Mat r}
    (hu : DifferentiableAt ℝ U t) (hv : DifferentiableAt ℝ V t) (w : Vec d) :
    fderiv ℝ (fun t => U t * V t) t w = U t * fderiv ℝ V t w + fderiv ℝ U t w * V t := by
  have hd (A : Vec d → Mat r) (h : DifferentiableAt ℝ A t) (i j : Fin r) :
      DifferentiableAt ℝ (fun t => A t i j) t := differentiableAt_pi.mp (differentiableAt_pi.mp h i) j
  have he (A : Vec d → Mat r) (h : DifferentiableAt ℝ A t) (i j : Fin r) :
      fderiv ℝ A t w i j = fderiv ℝ (fun t => A t i j) t w := by
    rw [fderiv_apply (differentiableAt_pi.mp h i) j, fderiv_apply h i]
    rfl
  have hh : DifferentiableAt ℝ (fun t => U t * V t) t := by
    refine differentiableAt_pi.mpr fun i => differentiableAt_pi.mpr fun j => ?_
    change DifferentiableAt ℝ (fun t => ∑ k, U t i k * V t k j) t
    exact DifferentiableAt.fun_sum fun k _ => (hd U hu i k).fun_mul (hd V hv k j)
  ext i j
  rw [he _ hh, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
  change fderiv ℝ (fun t => ∑ k, U t i k * V t k j) t w = _
  rw [← Finset.sum_add_distrib, fderiv_fun_sum (fun k _ => (hd U hu i k).fun_mul (hd V hv k j)),
    ContinuousLinearMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [fderiv_fun_mul (hd U hu i k) (hd V hv k j), he U hu, he V hv]
  simp [mul_comm]

private theorem separate (a b : ℂ)
    (h : ∀ w : Circle, (1-(w : ℂ))*a + (1-(w : ℂ)⁻¹)*b = 0) : a = 0 ∧ b = 0 := by
  have hp := h (-1)
  simp only [Circle.coe_neg, Circle.coe_one, inv_neg, inv_one] at hp
  have he : b = -a := by linear_combination hp / 2
  let i : Circle := ⟨Complex.I, show Complex.I ∈ Metric.sphere (0 : ℂ) 1 by simp⟩
  have hi := h i
  change (1-Complex.I)*a + (1-Complex.I⁻¹)*b = 0 at hi
  rw [Complex.inv_I, he] at hi
  have ha : Complex.I * a = 0 := by linear_combination -hi / 2
  rw [(mul_eq_zero.mp ha).resolve_left Complex.I_ne_zero] at he ⊢
  simp [he]

/-- The difference between the original and the rotated
connection forms in a flat marking. -/
noncomputable def difference (z : Circle) (A B : Mat r) : Mat r :=
  (1 - (z : ℂ)) • A + (1 - (z : ℂ)⁻¹) • B

theorem weights_of_product (U : Circle → Mat r) (A B : Mat r)
    (h : ∀ z w, difference (z*w) A B * U z = U z * difference w A B + difference z A B * U z)
    (z : Circle) :
    U z * A = (z : ℂ) • (A * U z) ∧ U z * B = (z : ℂ)⁻¹ • (B * U z) := by
  have hh (i j : Fin r) : (U z * A) i j = (z : ℂ) * (A * U z) i j ∧
      (U z * B) i j = (z : ℂ)⁻¹ * (B * U z) i j := by
    refine And.imp sub_eq_zero.mp sub_eq_zero.mp (separate _ _ ?_)
    intro w
    have he := congrArg (fun X : Mat r => X i j) (h z w)
    simp only [difference, Circle.coe_mul, mul_inv_rev, add_mul, mul_add, smul_mul_assoc,
      mul_smul_comm, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at he
    linear_combination -he
  exact ⟨Matrix.ext fun i j => (hh i j).1, Matrix.ext fun i j => (hh i j).2⟩

end ZilberPink.Coordinates.HodgeRotation
