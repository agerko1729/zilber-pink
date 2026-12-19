import ZilberPink.QCCurve
import ZilberPink.QCRates
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Separating monomials on the real part of the curve

After dividing by the slowest decaying monomial, evaluation
tends to that monomial's coefficient. The common decay
factor of the curve still tends to zero after this division.
-/

namespace ZilberPink.Separation.Curve

open Filter MvPolynomial
open scoped Topology

variable {d : ℕ}

private theorem factors_monomial (e : Fin d →₀ ℕ) (t : ℝ) :
    (∏ i, factors d t i ^ e i) = (Real.exp (-(rate e).eval t) : ℂ) := by
  rw [eval_rate,← Finset.sum_neg_distrib,Real.exp_sum,Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [factors,← Complex.ofReal_pow,← Real.exp_nat_mul,mul_neg]

private theorem scaled_eval (p : MvPolynomial (Fin d) ℂ) (e : Fin d →₀ ℕ) (t : ℝ) :
    eval (factors d t) p * (Real.exp ((rate e).eval t) : ℂ) =
      ∑ j ∈ p.support, p.coeff j * (Real.exp (-((rate j).eval t - (rate e).eval t)) : ℂ) := by
  rw [eval_eq',Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [factors_monomial,mul_assoc,← Complex.ofReal_mul,← Real.exp_add,neg_sub,sub_eq_add_neg,add_comm]

theorem polynomial_limit {p : MvPolynomial (Fin d) ℂ} (hp : p ≠ 0) :
    ∃ e ∈ p.support, Tendsto (fun t : ℝ => eval (factors d t) p * (Real.exp ((rate e).eval t) : ℂ))
      atTop (𝓝 (p.coeff e)) := by
  classical
  obtain ⟨e,he,h⟩ := exists_least_rate p.support (support_nonempty.mpr hp)
  have ht (j) (hj : j ∈ p.support) :
      Tendsto (fun t : ℝ => p.coeff j * (Real.exp (-((rate j).eval t - (rate e).eval t)) : ℂ))
        atTop (𝓝 (if j = e then p.coeff e else 0)) := by
    by_cases heq : j = e
    · subst j
      simp
    have hz := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (h j hj heq))
    simpa only [Function.comp_apply,if_neg heq,Complex.ofReal_zero,mul_zero] using
      ((Complex.continuous_ofReal.tendsto 0).comp hz).const_mul (p.coeff j)
  refine ⟨e,he,?_⟩
  simp_rw [scaled_eval]
  simpa only [Finset.sum_ite_eq',if_pos he] using tendsto_finsetSum p.support ht

theorem polynomial_eq_zero (p : MvPolynomial (Fin d) ℂ) {C : ℝ}
    (h : ∀ᶠ t in atTop, ‖eval (factors d t) p‖ ≤ C * decay d t) : p = 0 := by
  by_contra hn
  obtain ⟨e,he,hl⟩ := polynomial_limit hn
  have ht : Tendsto (fun t : ℝ => C * Real.exp (-(t^(d+1) - (rate e).eval t))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero] using
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (gap_tendsto e))).const_mul C
  have hz : Tendsto (fun t : ℝ => eval (factors d t) p * (Real.exp ((rate e).eval t) : ℂ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ht
    filter_upwards [h] with t hf
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    refine (mul_le_mul_of_nonneg_right hf (Real.exp_pos _).le).trans_eq ?_
    rw [decay,mul_assoc,← Real.exp_add,neg_sub,sub_eq_add_neg,add_comm]
  exact mem_support_iff.mp he (tendsto_nhds_unique hl hz)

end ZilberPink.Separation.Curve
