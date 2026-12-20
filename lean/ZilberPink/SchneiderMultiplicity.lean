import ZilberPink.SchneiderFactors

/-!
# Multiplicity of a bivariate polynomial along a pair of cubic flows
-/

namespace ZilberPink.Schneider

open Legendre.AtInfinity Legendre.CuspBalance Polynomial Filter
open scoped Topology
noncomputable section

/-- A uniform polynomial bound, assuming that there is no mixed
irreducible relation tangent to the two cubic differential equations. -/
theorem multiplicity_bound (A B : Polynomial ℂ) (ha : A.natDegree ≤ 3) (hb : B.natDegree ≤ 3)
    (ht : ∀ P : Bivar, Irreducible P → 0 < P.natDegree → 0 < innerDegree P → ¬ P ∣ tangency A B P)
    (f g : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (hu : deriv f 0 ≠ 0) (hv : deriv g 0 ≠ 0)
    (he : ∀ᶠ t in 𝓝 0, (deriv f t)^2 = A.eval (f t) ∧ (deriv g t)^2 = B.eval (g t))
    (D : ℕ) (Q : Bivar) (hn : Q ≠ 0) (hQ : Q.natDegree ≤ D) (hQ' : innerDegree Q ≤ D) :
    ∃ k ≤ (D+2)^6, iteratedDeriv k (fun t => value Q (f t) (g t)) 0 ≠ 0 := by
  have hd : size Q ≤ 2*D := by unfold size;omega
  have h := order_factors ha hb ht hf hg hu hv he (2*D) Q hn hd
  have h₀ : size Q * limit (2*D) ≤ (D+2)^6 :=
    (Nat.mul_le_mul_right _ hd).trans (by unfold limit;ring_nf;omega)
  have h' : ord f g Q < (↑((D+2)^6+1 : ℕ) : ℕ∞) := h.trans_lt (by exact_mod_cast Nat.lt_succ_of_le h₀)
  by_contra! hz
  exact h'.not_ge ((natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (analyticAt_value hf hg Q)).mpr
    fun k hk => hz k (Nat.lt_succ_iff.mp hk))
end
end ZilberPink.Schneider
