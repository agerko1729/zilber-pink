import ZilberPink.HiggsScalarRational
import ZilberPink.PlaneComparisonValues

/-!
# Field derivatives at a removable singularity of a rational germ

Cancel the common powers of the local parameter before
differentiating a polynomial quotient. Values on the
algebraic inputs then determine the derivative by density.
-/

namespace ZilberPink.ArithmeticDerivation

open Filter
open scoped Topology
noncomputable section

local notation "l" => 𝓝[≠] (0:ℂ)

theorem eq_of_dense {E : Type*} [NormedAddCommGroup E] {f g : ℂ → E} {t : ℂ}
    (hf : ContinuousAt f t) (hg : ContinuousAt g t)
    (h : ∀ᶠ z in 𝓝 t, IsAlgebraic ℚ z → f z = g z) : f t = g t := by
  by_contra hn
  have hh := (hf.sub hg).eventually_ne (sub_ne_zero.mpr hn)
  obtain ⟨z,hz,ha⟩ := Specialization.algebraic_near t (h.and hh)
  exact hz.2 (sub_eq_zero.mpr (hz.1 ha))

namespace Rational

variable {f g : ℂ → ℂ}

theorem regular (h : Rational f) (hf : AnalyticAt ℂ f 0) :
    ∃ a b : Polynomial ℂ, b.eval 0 ≠ 0 ∧ f =ᶠ[l] fun t => a.eval t / b.eval t := by
  have hk (n : ℕ) (a b : Polynomial ℂ) (hb : b.natDegree ≤ n)
      (h : ∀ᶠ t in l, b.eval t ≠ 0 ∧ f t = a.eval t / b.eval t) :
      ∃ u v : Polynomial ℂ, v.eval 0 ≠ 0 ∧ f =ᶠ[l] fun t => u.eval t / v.eval t := by
    induction n using Nat.strong_induction_on generalizing a b with
    | h n ih =>
      by_cases he : b.eval 0 = 0
      swap
      · exact ⟨a,b,he,h.mono fun _ ht => ht.2⟩
      have ha : AnalyticAt ℂ a.eval 0 := analyticAt_id.aeval_polynomial _
      have hc : AnalyticAt ℂ b.eval 0 := analyticAt_id.aeval_polynomial _
      have hs : ∀ᶠ t in l, a.eval t = f t * b.eval t :=
        h.mono fun _ ht => ((eq_div_iff ht.1).mp ht.2).symm
      have hd : a.eval 0 = 0 := by
        have := ((ha.frequently_eq_iff_eventually_eq (hf.fun_mul hc)).mp hs.frequently).self_of_nhds
        simpa only [he,mul_zero] using this
      obtain ⟨u,rfl⟩ := Polynomial.X_dvd_iff.mpr (a.coeff_zero_eq_eval_zero.trans hd)
      obtain ⟨v,rfl⟩ := Polynomial.X_dvd_iff.mpr (b.coeff_zero_eq_eval_zero.trans he)
      have hv : v ≠ 0 := by
        obtain ⟨t,ht,_⟩ := h.exists
        rintro rfl
        simp at ht
      rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hv,Polynomial.natDegree_X] at hb
      apply ih v.natDegree (by omega) u v le_rfl
      filter_upwards [h,self_mem_nhdsWithin] with t ht hn
      simp only [Polynomial.eval_mul,Polynomial.eval_X,mul_div_mul_left _ _ (show t ≠ 0 from hn)] at ht
      exact ⟨right_ne_zero_of_mul ht.1,ht.2⟩
  obtain ⟨a,b,he⟩ := h
  exact hk b.natDegree a b le_rfl he

theorem analytic_variation {δ : ArithmeticDerivation} (h : Rational f) (hf : AnalyticAt ℂ f 0)
    (he : ∀ᶠ t in l, IsAlgebraic ℚ t → δ (f t) = g t) (hg : ∀ᶠ t in l, ContinuousAt g t) :
    ∃ F, AnalyticAt ℂ F 0 ∧ F =ᶠ[l] g := by
  obtain ⟨a,b,hb,hf'⟩ := h.regular hf
  obtain ⟨s,hs⟩ := δ.exists_first_ratio a b
  have ha : AnalyticAt ℂ s.eval 0 := analyticAt_id.aeval_polynomial s
  have hc : AnalyticAt ℂ b.eval 0 := analyticAt_id.aeval_polynomial b
  let F := fun t => s.eval t / (b.eval t)^2
  have hF : AnalyticAt ℂ F 0 := ha.div (hc.pow 2) (pow_ne_zero _ hb)
  have hh : ∀ᶠ t in l, IsAlgebraic ℚ t → F t = g t := by
    filter_upwards [hf',he,(hc.continuousAt.eventually_ne hb).filter_mono nhdsWithin_le_nhds] with t ht hu hn h
    exact ((hs t hn).eval h).symm.trans ((congrArg δ ht.symm).trans (hu h))
  refine ⟨F,hF,?_⟩
  filter_upwards [near hh,hF.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,hg] with t ht hf hg
  exact eq_of_dense hf.continuousAt hg ht

end Rational
end
end ZilberPink.ArithmeticDerivation
