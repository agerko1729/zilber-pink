import ZilberPink.LegendreGermPair

/-!
# Composition of analytic germs with conjugate Taylor coefficients
-/

namespace ZilberPink.OrbitDescent.Jet.GermPair

open Function Set Filter
open scoped Topology
noncomputable section

variable {σ : ArithmeticAut} {f g u v : ℂ → ℂ}

theorem derivative (h : GermPair σ f g) : GermPair σ (deriv f) (deriv g) :=
  ⟨h.left.deriv,h.right.deriv,fun n => by
    rw [← iteratedDeriv_succ',← iteratedDeriv_succ'];exact h.derivatives (n+1)⟩

private theorem chain (hf : AnalyticAt ℂ f 0) (hu : AnalyticAt ℂ u 0) (he : u 0 = 0) :
    deriv (f ∘ u) =ᶠ[𝓝 0] fun t => (deriv f ∘ u) t * deriv u t := by
  have ht := hu.continuousAt.tendsto
  rw [he] at ht
  filter_upwards [hu.eventually_analyticAt,ht.eventually hf.eventually_analyticAt] with t hu hf
  exact (hf.differentiableAt.hasDerivAt.comp _ hu.differentiableAt.hasDerivAt).deriv

theorem compose (h : GermPair σ f g) (k : GermPair σ u v) (hu : u 0 = 0) (hv : v 0 = 0) :
    GermPair σ (f ∘ u) (g ∘ v) := by
  refine ⟨h.left.comp_of_eq k.left hu,h.right.comp_of_eq k.right hv,fun n => ?_⟩
  induction n using Nat.strong_induction_on generalizing f g with
  | h n ih =>
    cases n with
    | zero => simpa only [iteratedDeriv_zero,Function.comp_apply,hu,hv] using h.derivatives 0
    | succ n =>
      have hf := h.derivative.left.comp_of_eq k.left hu
      have hg := h.derivative.right.comp_of_eq k.right hv
      rw [iteratedDeriv_succ',iteratedDeriv_succ',(chain h.left k.left hu).iteratedDeriv_eq n,
        (chain h.right k.right hv).iteratedDeriv_eq n,
        iteratedDeriv_fun_mul hf.contDiffAt k.derivative.left.contDiffAt,
        iteratedDeriv_fun_mul hg.contDiffAt k.derivative.right.contDiffAt,map_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [map_mul,map_mul,map_natCast,ih m (Finset.mem_range.mp hm) h.derivative,k.derivative.derivatives]
end
end ZilberPink.OrbitDescent.Jet.GermPair
