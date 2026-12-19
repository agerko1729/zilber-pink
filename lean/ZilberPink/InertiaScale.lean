import ZilberPink.InertiaRoot
import ZilberPink.InertiaPlace

/-!
# Clearing the parameter and value denominators near infinity
-/

namespace ZilberPink.RiemannCover.Inertia

open Function Set Filter Polynomial
open scoped Topology
noncomputable section

namespace Equation

variable (b : Place) (N : ℕ)

theorem clears (p : Equation) : ∃ (q : Equation) (K : ℕ), ∀ t ≠ 0, ∀ w : ℂ,
    atPair q t w = t^K * atPair p (b.input t) (w/t^N) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨u,n,hu⟩ := hp
    obtain ⟨v,m,hv⟩ := hq
    refine ⟨C (X^m)*u+C (X^n)*v,n+m,fun t ht w => ?_⟩
    unfold atPair at hu hv ⊢
    simp only [eval₂_add,eval₂_mul,eval₂_C,hu t ht,hv t ht,pow_add]
    change (X^m : Polynomial ℂ).eval t * _ + (X^n : Polynomial ℂ).eval t * _ = _
    rw [eval_pow,eval_pow,eval_X]
    ring
  | monomial i a =>
    obtain ⟨v,n,hv⟩ := b.clears a
    refine ⟨monomial i v, n+N*i, fun t ht w => ?_⟩
    simp only [atPair,eval₂_monomial,pow_add,pow_mul,div_pow]
    change v.eval t * _ = _ * (a.eval (b.input t) * _)
    rw [hv t ht]
    field_simp

private theorem deriv_value (p : Equation) (t w : ℂ) :
    HasDerivAt (atPair p t) (atPair p.derivative t w) w := by
  unfold atPair
  simpa only [eval₂_eq_eval_map,derivative_map] using (p.map (evalRingHom t)).hasDerivAt w

theorem scaled_root (p : Equation) (σ : ℂ ≃+* ℂ) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (he : ∀ᶠ t in 𝓝[≠] (0:ℂ), atPair p (b.input t) (f t / t^N) = 0 ∧
        atPair p.derivative (b.input t) (f t / t^N) ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ ∀ᶠ t in 𝓝[≠] (0:ℂ),
      atPair (twist p σ) ((b.conjugate σ).input t) (g t / t^N) = 0 := by
  obtain ⟨q,K,hq⟩ := clears b N p
  have he' : ∀ᶠ t in 𝓝 (0:ℂ), atPair q t (f t) = 0 := by
    refine cancel_germ (analytic_graph q hf).continuousAt continuousAt_const ?_
    filter_upwards [eventually_nhdsWithin_iff.mp he] with t ht
    by_cases hn : t = 0
    · simp [hn]
    rw [hq t hn,(ht hn).1,mul_zero]
  have hd' : ∀ᶠ t in 𝓝[≠] (0:ℂ), atPair q.derivative t (f t) ≠ 0 := by
    filter_upwards [he,self_mem_nhdsWithin] with t ht hn
    have hd := ((deriv_value p (b.input t) (f t/t^N)).comp (f t)
      ((hasDerivAt_id (f t)).div_const (t^N))).const_mul (t^K)
    have h := (deriv_value q t (f t)).unique
      (hd.congr_of_eventuallyEq (.of_forall (hq t hn)))
    rw [h]
    exact mul_ne_zero (pow_ne_zero _ hn) (mul_ne_zero ht.2 (div_ne_zero one_ne_zero (pow_ne_zero _ hn)))
  obtain ⟨g,hg,_,hg'⟩ := exists_twisted_root σ hf he' (hd'.frequently.filter_mono nhdsWithin_le_nhds)
  rw [map_zero] at hg hg'
  refine ⟨g,hg,?_⟩
  filter_upwards [hg'.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hn
  obtain ⟨x,rfl⟩ := σ.surjective t
  obtain ⟨y,hy⟩ := σ.surjective (g (σ x))
  have hx : x ≠ 0 := (map_ne_zero σ).mp hn
  rw [← hy,atPair_twist,map_eq_zero,hq x hx,mul_eq_zero] at ht
  rw [← hy,b.input_conjugate,← map_pow,← map_div₀,atPair_twist,ht.resolve_left (pow_ne_zero _ hx),map_zero]

end Equation

end
end ZilberPink.RiemannCover.Inertia
