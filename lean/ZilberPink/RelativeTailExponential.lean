import ZilberPink.RelativeTailDominate

/-!
# A uniform two-sided exponential moment controls quadratic tails
-/

namespace ZilberPink.Transport.Law

open Function Set Filter
open scoped Topology
noncomputable section

open MeasureTheory

theorem cubic_le_exp (x : ℝ) : |x|^3 ≤ Real.exp (3*x) + Real.exp (-3*x) := by
  have h : |x| ≤ Real.exp |x| := by linarith only [Real.add_one_le_exp |x|]
  have ht := pow_le_pow_left₀ (abs_nonneg x) h 3
  rw [← Real.exp_nat_mul] at ht
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx] at ht ⊢
    exact ht.trans (le_add_of_nonneg_right (Real.exp_pos _).le)
  rw [abs_of_neg (lt_of_not_ge hx)] at ht ⊢
  rw [mul_neg,← neg_mul] at ht
  exact ht.trans (le_add_of_nonneg_left (Real.exp_pos _).le)

def expSum (x : ℝ) := Real.exp (3*x) + Real.exp (-3*x)

theorem exponential_tail (P : Law) (hi : Integrable expSum P.μ) (s : ℝ) :
    s * P.quadraticTail s ≤ ∫ x, expSum x ∂P.μ := by
  unfold quadraticTail
  rw [← integral_const_mul]
  refine integral_mono ((P.tail_integrable s).const_mul s) hi ?_
  intro x
  change s * (if s < |x| then x^2 else 0) ≤ expSum x
  split_ifs with hs
  · calc
      _ ≤ |x| * x^2 := mul_le_mul_of_nonneg_right hs.le (sq_nonneg _)
      _ = |x|^3 := by rw [← sq_abs x]; ring
      _ ≤ _ := cubic_le_exp x
  simp only [mul_zero,expSum]
  positivity

variable {I : Type*} {l : Filter I} {A : I → Law} {C : ℝ}

theorem smallTails_of_exponential (h : ∀ᶠ i in l, Integrable expSum (A i).μ ∧
    (∫ x, expSum x ∂(A i).μ) ≤ C) : SmallTails l A := by
  intro ε hε
  obtain ⟨n,hn⟩ := exists_nat_gt (C/ε)
  refine ⟨n,h.mono fun i hi => ?_⟩
  have he := ((A i).exponential_tail hi.1 n).trans_lt (hi.2.trans_lt ((div_lt_iff₀ hε).mp hn))
  exact lt_of_mul_lt_mul_left he (Nat.cast_nonneg _)

theorem smallTails_of_bounded (h : ∀ᶠ i in l, ∀ᵐ x ∂(A i).μ, |x| ≤ C) : SmallTails l A := by
  intro ε hε
  obtain ⟨n,hn⟩ := exists_nat_gt C
  refine ⟨n,h.mono fun i hi => ?_⟩
  have hz : (A i).quadraticTail n = 0 :=
    integral_eq_zero_of_ae (hi.mono fun _ hx => if_neg (not_lt.mpr (hx.trans hn.le)))
  rwa [hz]

end
end ZilberPink.Transport.Law
