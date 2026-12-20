import ZilberPink.CuspBalanceTwist

/-!
# Partial derivatives and a polynomial test for tangency
-/

namespace ZilberPink.Schneider

open Legendre.AtInfinity Legendre.CuspBalance Polynomial Filter
open scoped Topology
noncomputable section

def partialY (P : Bivar) : Bivar :=
  ∑ i ∈ Finset.range (P.natDegree+1), monomial i (P.coeff i).derivative

def tangency (A B : Polynomial ℂ) (P : Bivar) : Bivar :=
  P.derivative^2 * A.map C - (partialY P)^2 * C B

theorem coeff_partialY (P : Bivar) (i : ℕ) : (partialY P).coeff i = (P.coeff i).derivative := by
  rw [partialY,finsetSum_coeff,Finset.sum_eq_single i,coeff_monomial_same]
  · exact fun _ _ h => coeff_monomial_of_ne _ h.symm
  intro h
  rw [Finset.mem_range,not_lt] at h
  rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < i),derivative_zero,map_zero,coeff_zero]

theorem partialY_add (P Q : Bivar) : partialY (P+Q) = partialY P + partialY Q := by
  apply Polynomial.ext
  simp [coeff_partialY]

theorem partialY_monomial (n : ℕ) (p : Polynomial ℂ) : partialY (monomial n p) = monomial n p.derivative := by
  apply Polynomial.ext
  intro i
  rw [coeff_partialY,coeff_monomial,coeff_monomial]
  split_ifs <;> simp

theorem value_add (P Q : Bivar) (x y : ℂ) : value (P+Q) x y = value P x y + value Q x y := eval₂_add ..
theorem value_mul (P Q : Bivar) (x y : ℂ) : value (P*Q) x y = value P x y * value Q x y := eval₂_mul ..
theorem value_monomial (n : ℕ) (p : Polynomial ℂ) (x y : ℂ) :
    value (monomial n p) x y = p.eval y * x^n := eval₂_monomial ..

theorem value_tangency (A B : Polynomial ℂ) (P : Bivar) (x y : ℂ) :
    value (tangency A B P) x y = value P.derivative x y ^ 2 * A.eval x -
      value (partialY P) x y ^ 2 * B.eval y := by
  have he : (evalRingHom y).comp C = RingHom.id ℂ := RingHom.ext fun _ => eval_C
  simp only [tangency,value,eval₂_sub,eval₂_mul,eval₂_pow,eval₂_map,he,eval₂_C]
  rfl

theorem hasDerivAt_value {f g : ℂ → ℂ} {u v z : ℂ}
    (hf : HasDerivAt f u z) (hg : HasDerivAt g v z) (P : Bivar) :
    HasDerivAt (fun t => value P (f t) (g t))
      (value P.derivative (f z) (g z)*u + value (partialY P) (f z) (g z)*v) z := by
  induction P using Polynomial.induction_on' with
  | add P Q ih ik =>
    simp only [map_add,partialY_add,value_add]
    exact (ih.add ik).congr_deriv (by ring)
  | monomial n p =>
    simp only [derivative_monomial,partialY_monomial,value_monomial,eval_mul,eval_natCast]
    exact (((p.hasDerivAt (g z)).comp z hg).mul (hf.pow n)).congr_deriv (by dsimp; ring)

theorem analyticAt_value {f g : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z)
    (P : Bivar) : AnalyticAt ℂ (fun t => value P (f t) (g t)) z := by
  induction P using Polynomial.induction_on' with
  | add P Q ih ik => simp only [value_add]; exact ih.add ik
  | monomial n p =>
    simp only [value_monomial]
    exact ((AnalyticAt.aeval_polynomial hg p).mul (hf.pow n))

end
end ZilberPink.Schneider
