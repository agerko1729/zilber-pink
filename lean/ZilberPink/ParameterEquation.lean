import ZilberPink.ParameterPolynomial

/-!
# Roots of bounded plane equations
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

namespace Equation
variable {y : ℂ} {A B : ℝ} (c : ℕ → ℂ) (k : ℕ)

/-- The last term bounds the root even if specialization erases lower terms. -/
theorem root_estimate (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hc : ∀ i < k, ‖c i‖ ≤ Real.exp A) (hl : Real.exp (-B) ≤ ‖c k‖)
    (he : ∑ i ∈ Finset.range (k+1), c i * y^i = 0) : ‖y‖ ≤ Real.exp ((k:ℝ)+A+B) := by
  by_cases h : ‖y‖ ≤ 1
  · exact h.trans (Real.one_le_exp_iff.mpr (by positivity))
  have hy := lt_of_not_ge h
  rw [Finset.sum_range_succ] at he
  have hi : ‖c k‖ * ‖y‖^k = ‖∑ i ∈ Finset.range k, c i * y^i‖ := by
    rw [← norm_pow,← norm_mul,eq_neg_of_add_eq_zero_right he,norm_neg]
  have hh : (Real.exp (-B) * ‖y‖) * ‖y‖^k ≤ Real.exp ((k:ℝ)+A) * ‖y‖^k := by
    calc
      _ ≤ (‖c k‖ * ‖y‖^k) * ‖y‖ := by rw [mul_right_comm]; gcongr
      _ ≤ (∑ i ∈ Finset.range k, ‖c i * y^i‖) * ‖y‖ := by rw [hi]; gcongr; exact norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range k, Real.exp A * ‖y‖^k := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun i hi => ?_
        rw [norm_mul,norm_pow,mul_assoc,← pow_succ]
        exact mul_le_mul (hc _ (Finset.mem_range.mp hi))
          (pow_le_pow_right₀ hy.le (Finset.mem_range.mp hi)) (by positivity) (by positivity)
      _ ≤ _ := by
        simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Real.exp_add,← mul_assoc]
        gcongr
        linarith only [Real.add_one_le_exp (k:ℝ)]
  have ht := le_of_mul_le_mul_right hh (show 0 < ‖y‖^k by positivity)
  rw [Real.exp_neg,inv_mul_eq_div] at ht
  rw [Real.exp_add]
  exact (div_le_iff₀ (Real.exp_pos _)).mp ht

/-- Bidegree and embedded coefficient bounds on a plane equation.
Only the leading term in the leading coefficient needs a lower bound. -/
structure Bounded (P : Finset ℂ) (d : ℕ) (H : ℝ) (p : Polynomial (Polynomial ℂ)) : Prop where
  degree : p.natDegree ≤ d
  coeff_degree : ∀ i, (p.coeff i).natDegree ≤ d
  upper : ∀ i j, ‖(p.coeff i).coeff j‖ ≤ Real.exp H
  lower : Real.exp (-H) ≤ ‖p.leadingCoeff.leadingCoeff‖
  removed : ∀ z ∈ p.leadingCoeff.roots, z ∈ P

variable {P : Finset ℂ} {d : ℕ} {H L : ℝ} {p : Polynomial (Polynomial ℂ)}

theorem Bounded.estimate (h : Bounded P d H p) (hH : 0 ≤ H) (hL : 0 ≤ L)
    {z : ℂ} (hz : ‖z‖ ≤ Real.exp L) (hg : ∀ a ∈ P, Real.exp (-L) ≤ dist z a)
    (he : Polynomial.eval₂ (Polynomial.evalRingHom z) y p = 0) :
    ‖y‖ ≤ Real.exp (2*(H+d*(1+L))) := by
  rw [Polynomial.eval₂_eq_sum_range] at he
  have h₁ (i) := eval_upper hL d (p.coeff i) z (h.coeff_degree i) (h.upper i) hz
  have h₂ := eval_lower hL d p.leadingCoeff z (h.coeff_degree _) h.lower (fun a ha => hg a (h.removed a ha))
  have hr := root_estimate (fun i => (p.coeff i).eval z) p.natDegree
    (by positivity : 0 ≤ H+d*(1+L)) (by positivity : 0 ≤ H+d*L) (fun i _ => h₁ i) h₂ he
  refine hr.trans (Real.exp_le_exp.mpr ?_)
  linarith only [show (p.natDegree:ℝ) ≤ d from Nat.cast_le.mpr h.degree]

end Equation

end
end ZilberPink.Energy.Characters
