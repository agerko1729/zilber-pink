import ZilberPink.InertiaEquation

/-!
# Removing one order of contact of an analytic branch
-/

namespace ZilberPink.RiemannCover.Inertia

open Function Set Filter Polynomial
open scoped Topology
noncomputable section

theorem cancel_germ {f g : ℂ → ℂ} {b : ℂ} (hf : ContinuousAt f b) (hg : ContinuousAt g b)
    (h : ∀ᶠ t in 𝓝 b, (t-b)*f t = (t-b)*g t) : ∀ᶠ t in 𝓝 b, f t = g t := by
  have he : f b = g b := by
    by_contra hn
    have hu := (hf.sub hg).eventually_ne (sub_ne_zero.mpr hn)
    obtain ⟨t,⟨ht,hv⟩,hne⟩ := (((h.and hu).filter_mono
      (show 𝓝[≠] b ≤ 𝓝 b from nhdsWithin_le_nhds)).and self_mem_nhdsWithin).exists
    exact hv (sub_eq_zero.mpr (mul_left_cancel₀ (sub_ne_zero.mpr hne) ht))
  filter_upwards [h] with t ht
  by_cases hne : t = b
  · exact hne ▸ he
  exact mul_left_cancel₀ (sub_ne_zero.mpr hne) ht

namespace Equation

variable {p : Equation} {b c : ℂ}

private def line (b c : ℂ) : Equation := C (C c) + C (X-C b) * X

private theorem eval_line (p : Equation) (b c t w : ℂ) :
    atPair (p.comp (line b c)) t w = atPair p t (c+(t-b)*w) := by
  simp [atPair,line,eval₂_comp]

private theorem eval_factor (p : Equation) (b t w : ℂ) :
    atPair (C (X-C b)*p) t w = (t-b)*atPair p t w := by
  simp [atPair]

private theorem separate (hz : atPair p b c = 0) : ∃ q : Equation,
    (∀ t w, atPair p t (c+(t-b)*w) = (t-b)*atPair q t w) ∧
    (∀ t w, atPair p.derivative t (c+(t-b)*w) = atPair q.derivative t w) := by
  obtain ⟨q,hq⟩ := divide (p := p.comp (line b c)) (b := b) (by simp [eval_line,hz])
  refine ⟨q,fun t w => by rw [← eval_line,hq,eval_factor],?_⟩
  have hl : (line b c).derivative = C (X-C b) := by simp [line,derivative_mul]
  have hd := congrArg derivative hq
  rw [derivative_comp,hl,derivative_mul,derivative_C,zero_mul,zero_add] at hd
  have hn : (C (X-C b) : Equation) ≠ 0 := by
    intro he
    exact X_sub_C_ne_zero b (C_injective (he.trans C_0.symm))
  have he := mul_left_cancel₀ hn hd
  exact fun t w => by rw [← eval_line,he]

theorem remove {g : ℂ → ℂ} (hg : AnalyticAt ℂ g b)
    (hz : ∀ᶠ t in 𝓝 b, atPair p t (c+(t-b)*g t) = 0) (hd : atPair p.derivative b c = 0) :
    ∃ q : Equation, (∀ t w, atPair p t (c+(t-b)*w) = (t-b)^2*atPair q t w) ∧
      (∀ t w, atPair p.derivative t (c+(t-b)*w) = (t-b)*atPair q.derivative t w) ∧
      ∀ᶠ t in 𝓝 b, atPair q t (g t) = 0 := by
  have h₀ : atPair p b c = 0 := by simpa using hz.self_of_nhds
  obtain ⟨a,ha,he⟩ := separate h₀
  have hv : ∀ᶠ t in 𝓝 b, atPair a t (g t) = 0 :=
    cancel_germ (analytic_graph a hg).continuousAt continuousAt_const
      (hz.mono fun t ht => by rw [← ha,ht,mul_zero])
  have h₁ (w) : atPair a.derivative b w = 0 := by simp [← he,hd]
  obtain ⟨q,hq⟩ := divide (constant h₁ hv.self_of_nhds)
  refine ⟨q,fun t w => ?_,fun t w => ?_,?_⟩
  · rw [ha,hq,eval_factor,pow_two,mul_assoc]
  · rw [he,hq,derivative_mul,derivative_C,zero_mul,zero_add,eval_factor]
  refine cancel_germ (analytic_graph q hg).continuousAt continuousAt_const ?_
  exact hv.mono fun t ht => by rw [← eval_factor,← hq,ht,mul_zero]

end Equation

end
end ZilberPink.RiemannCover.Inertia
