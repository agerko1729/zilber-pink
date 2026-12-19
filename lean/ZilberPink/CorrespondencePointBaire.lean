import ZilberPink.CorrespondencePointCountable
import ZilberPink.MarkedImage
import ZilberPink.UpperChartsQuadratic

/-!
# Obtaining one rational period match from pointwise orbit conditions
-/

namespace ZilberPink.Legendre

open Set Filter Coordinates UpperCharts
open scoped Topology
noncomputable section

private abbrev Test := (ℚ × ℚ) ⊕ (ℚ × ℚ) ⊕ RationalChange 2

private def equation (u v : ℂ) : Test → ℂ
  | .inl p => u^2 - ((p.1:ℂ)*u+p.2)
  | .inr (.inl p) => v^2 - ((p.1:ℂ)*v+p.2)
  | .inr (.inr e) => e.l 0 0*u+e.l 0 1 - v*(e.l 1 0*u+e.l 1 1)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {a : E} {f g : E → ℂ}

private theorem analytic_equation (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a) (i : Test) :
    AnalyticAt ℂ (fun t => equation (f t) (g t) i) a := by
  rcases i with p | p | e
  · exact (hf.pow 2).sub ((analyticAt_const.mul hf).add analyticAt_const)
  · exact (hg.pow 2).sub ((analyticAt_const.mul hg).add analyticAt_const)
  exact ((analyticAt_const.mul hf).add analyticAt_const).sub (hg.mul ((analyticAt_const.mul hf).add analyticAt_const))

omit [NormedSpace ℂ E] in
private theorem constant_of_quadratic (hf : ContinuousAt f a) {c d : ℂ}
    (he : ∀ᶠ t in 𝓝 a, f t ^ 2 - (c * f t + d) = 0) :
    ∀ᶠ t in 𝓝 a, f t = f a := by
  have h₀ := he.self_of_nhds
  have ht : ∀ᶠ t in 𝓝 a, f t = f a ∨ f t = c - f a := by
    filter_upwards [he] with t h
    have hz : (f t - f a) * (f t - (c - f a)) = 0 := by linear_combination h - h₀
    simpa only [mul_eq_zero,sub_eq_zero] using hz
  by_cases h : f a = c - f a
  · exact ht.mono fun _ h' => h'.elim id (fun k => k.trans h.symm)
  filter_upwards [ht,hf.eventually_ne h] with _ h' hn
  exact h'.resolve_right hn

theorem exists_match_germ [CompleteSpace E] (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a)
    (hn : ¬ ∀ᶠ t in 𝓝 a, f t = f a) (hm : ¬ ∀ᶠ t in 𝓝 a, g t = g a)
    (he : ∀ᶠ t in 𝓝 a, QuadraticSlope (f t) ∨ QuadraticSlope (g t) ∨
      ∃ e : RationalChange 2, Matches e.l (f t) (g t)) :
    ∃ e : RationalChange 2, ∀ᶠ t in 𝓝 a, Matches e.l (f t) (g t) := by
  let F := fun i t => equation (f t) (g t) i
  have ha : ∀ᶠ t in 𝓝 a, ∀ i, AnalyticAt ℂ (F i) t := by
    filter_upwards [hf.eventually_analyticAt,hg.eventually_analyticAt] with t h k i
    exact analytic_equation h k i
  have hh : ∀ᶠ t in 𝓝 a, ∃ i, F i t = 0 := by
    filter_upwards [he] with t h
    rcases h with ⟨p,q,h⟩ | ⟨p,q,h⟩ | ⟨e,h⟩
    · exact ⟨.inl (p,q),sub_eq_zero.mpr h⟩
    · exact ⟨.inr (.inl (p,q)),sub_eq_zero.mpr h⟩
    exact ⟨.inr (.inr e),sub_eq_zero.mpr h⟩
  obtain ⟨i,hi⟩ := ComplexGerms.exists_eventually_eq_zero_of_countable F ha hh
  rcases i with p | p | e
  · exact (hn (constant_of_quadratic hf.continuousAt hi)).elim
  · exact (hm (constant_of_quadratic hg.continuousAt hi)).elim
  exact ⟨e,hi.mono fun _ h => sub_eq_zero.mp h⟩

end
end ZilberPink.Legendre
