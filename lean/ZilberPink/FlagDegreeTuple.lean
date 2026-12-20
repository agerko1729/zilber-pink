import ZilberPink.FlagDegreeTests

/-!
# A uniform degree bound from the weighted scalar tests
-/

namespace ZilberPink.Coordinates.FlagDegree

open Filter Fuchsian Polynomial
open scoped Topology
noncomputable section

variable {I : Type} {P : Finset ℂ} {N : ℕ} {v : I → Polynomial ℂ} {q : ℂ → ℝ}

private theorem factor_at_infinity (p : Polynomial ℂ) (hd : (P.card+1)*(N+1) < p.natDegree) :
    ∃ B : ℂ → ℂ, ContinuousAt B 0 ∧ ∀ᶠ t in 𝓝[≠] (0:ℂ),
      poles P t⁻¹ ^ (N+1) = t^(N+1) * p.eval t⁻¹^2 * B t := by
  have hp : p ≠ 0 := by rintro rfl; simp at hd
  have hi : p.reverse.eval 0 ≠ 0 := by
    rw [← coeff_zero_eq_eval_zero,coeff_zero_reverse]; exact leadingCoeff_ne_zero.mpr hp
  have hf : AnalyticAt ℂ p.reverse.eval 0 := analyticAt_id.aeval_polynomial _
  let n := p.natDegree*2 - (P.card+1)*(N+1)
  have hn : P.card*(N+1)+(N+1)+n = p.natDegree*2 := by
    unfold n
    rw [add_mul,one_mul] at hd ⊢
    omega
  let a := fun t : ℂ => ∏ z ∈ P, (1 - t*z)
  have ha : AnalyticAt ℂ a 0 := P.analyticAt_fun_prod fun _ _ =>
    analyticAt_const.sub (analyticAt_id.mul analyticAt_const)
  refine ⟨fun t => t^n * a t^(N+1) / p.reverse.eval t^2,
    (((analyticAt_id.pow n).mul (ha.pow _)).div (hf.pow 2) (pow_ne_zero _ hi)).continuousAt,?_⟩
  filter_upwards [self_mem_nhdsWithin,(hf.continuousAt.eventually_ne hi).filter_mono nhdsWithin_le_nhds]
    with t ht hv
  have he : t^P.card * poles P t⁻¹ = a t := by
    unfold poles a
    rw [← Finset.prod_const,← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun z _ => by rw [mul_sub,mul_inv_cancel₀ (show t ≠ 0 from ht)]
  rw [← he,← mul_div_assoc,eq_div_iff (pow_ne_zero _ hv),LogDegree.eval_reverse p ht,mul_pow,mul_pow]
  rw [← pow_mul,← pow_mul,← hn,pow_add,pow_add]
  ring

theorem Tests.degree (h : Tests P N v q) (i : I) : (v i).natDegree ≤ (P.card+1)*(N+1) := by
  by_contra! hd
  obtain ⟨B,hb,he⟩ := factor_at_infinity (v i) hd
  have hh : ∃ C : ℝ, ∀ᶠ t in 𝓝[≠] (0:ℂ), ‖t-0‖^N * value (v i) q t⁻¹ ≤ C := by
    simpa only [sub_zero] using h.infinity i
  refine h.nondecay (test_decay hb (g := fun t => value (v i) q t⁻¹) hh ?_)
  filter_upwards [he,LogDegree.off_inv P] with t ht hp
  refine ⟨(h.pos hp).le,?_⟩
  have hf := congrArg norm ht
  simp only [norm_mul,norm_pow] at hf
  unfold capped value
  rw [hf,sub_zero]
  ring

end
end ZilberPink.Coordinates.FlagDegree
