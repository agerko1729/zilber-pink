import ZilberPink.SpinJetChain
import ZilberPink.FrameTaylorShift

/-!
# Varying finite Taylor jets of an arbitrary holomorphic germ
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Drift

variable {δ : ArithmeticDerivation} {x : ℂ} {n : ℕ} {f g u v : ℂ → ℂ}

/-- No convergence of a series obtained by applying a field derivation to
all coefficients is required. -/
theorem exists_truncation (δ : ArithmeticDerivation) (n : ℕ) (hf : AnalyticAt ℂ f x) :
    ∃ g, Drift δ n x f g := by
  let c := fun k => δ (iteratedDeriv k f x) - δ x * iteratedDeriv (k+1) f x
  let v := fun k => c k / (k.factorial : ℂ)
  let F := fun t : ℂ => ∑ k ∈ Finset.range n, t^k * v k
  have ha (k : ℕ) : AnalyticAt ℂ (fun t : ℂ => t^k * v k) 0 := (analyticAt_id.pow k).mul analyticAt_const
  have hg : AnalyticAt ℂ F 0 := Finset.analyticAt_fun_sum _ fun k _ => ha k
  have he (k : ℕ) (hk : k < n) : iteratedDeriv k F 0 = c k := by
    unfold F
    rw [iteratedDeriv_fun_sum (fun i _ => (ha i).contDiffAt),Finset.sum_eq_single k]
    · simp only [iteratedDeriv_mul_const_field,iteratedDeriv_fun_pow_zero,ite_true]
      exact mul_div_cancel₀ _ (by exact_mod_cast k.factorial_ne_zero)
    · intro j _ hj
      simp only [iteratedDeriv_mul_const_field,iteratedDeriv_fun_pow_zero,if_neg hj.symm,Nat.cast_zero,zero_mul]
    exact fun hn => (hn (Finset.mem_range.mpr hk)).elim
  let g := fun t => F (-x+t)
  refine ⟨g,hf,hg.comp_of_eq (analyticAt_const.add analyticAt_id) (neg_add_cancel _),fun k hk => ?_⟩
  rw [show iteratedDeriv k g x = _ from congrFun (iteratedDeriv_comp_const_add k F (-x)) x,
    neg_add_cancel,he k hk]
  exact (sub_add_cancel ..).symm

end Drift
end
end ZilberPink.Fuchsian.SpinSquare
