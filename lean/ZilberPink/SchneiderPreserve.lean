import ZilberPink.SchneiderOperator

/-!
# Local invariance forced by divisibility of the tangency test
-/

namespace ZilberPink.Schneider

open Legendre.AtInfinity Legendre.CuspBalance Polynomial Filter
open scoped Topology
noncomputable section

private theorem preserve_zero {f g h : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (hh : AnalyticAt ℂ h 0)
    (h₀ : f 0 = 0) (hn : g 0 ≠ 0) (he : deriv f * g =ᶠ[𝓝 0] f * h) :
    ∀ᶠ z in 𝓝 0, f z = 0 := by
  have hd : analyticOrderAt (deriv f) 0+1 = analyticOrderAt f 0 := by
    simpa [h₀] using hf.analyticOrderAt_deriv_add_one
  have hm := analyticOrderAt_congr he
  rw [analyticOrderAt_mul hf.deriv hg,analyticOrderAt_mul hf hh,hg.analyticOrderAt_eq_zero.mpr hn,add_zero] at hm
  have ha : analyticOrderAt (deriv f) 0+1 ≤ analyticOrderAt (deriv f) 0 := by
    rw [hd,hm]
    exact le_self_add
  have ht : analyticOrderAt (deriv f) 0 = ⊤ := by
    by_contra hn
    exact lt_irrefl _ ((ENat.add_one_le_iff hn).mp ha)
  exact analyticOrderAt_eq_top.mp (by rw [← hd,ht,top_add])

theorem preserve {A B : Polynomial ℂ} {P : Bivar} (hp : P ∣ tangency A B P)
    {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (h₀ : value P (f 0) (g 0) = 0)
    (hn : value P.derivative (f 0) (g 0)*deriv f 0 - value (partialY P) (f 0) (g 0)*deriv g 0 ≠ 0)
    (hs : ∀ᶠ z in 𝓝 0, (deriv f z)^2 = A.eval (f z) ∧ (deriv g z)^2 = B.eval (g z)) :
    ∀ᶠ z in 𝓝 0, value P (f z) (g z) = 0 := by
  obtain ⟨Q,hQ⟩ := hp
  have h₁ := (analyticAt_value hf hg P.derivative).mul hf.deriv
  have h₂ := (analyticAt_value hf hg (partialY P)).mul hg.deriv
  refine preserve_zero (analyticAt_value hf hg P) (h₁.sub h₂) (analyticAt_value hf hg Q) h₀ hn ?_
  filter_upwards [hs,hf.eventually_analyticAt,hg.eventually_analyticAt] with z hz ha hb
  have hd := (hasDerivAt_value ha.differentiableAt.hasDerivAt hb.differentiableAt.hasDerivAt P).deriv
  have he := value_tangency A B P (f z) (g z)
  rw [hQ,value_mul,← hz.1,← hz.2] at he
  simp only [Pi.mul_apply,Pi.sub_apply,hd,he]
  ring

end
end ZilberPink.Schneider
