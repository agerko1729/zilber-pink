import ZilberPink.ImplicitRoot
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# An analytic identity on each parameter germ holds in a common neighborhood
-/

namespace ZilberPink.CurveMatch

open Function Set Filter
open scoped Topology
noncomputable section

variable {F : ℂ × ℂ → ℂ}

theorem uniform_zero (ha : AnalyticAt ℂ F (0,0)) (h : ∀ᶠ s in 𝓝 0, ∀ᶠ t in 𝓝 0, F (s,t) = 0) :
    ∀ᶠ q in 𝓝 (0,0), F q = 0 := by
  obtain ⟨S,hS,T,hT,hp⟩ := mem_nhds_prod_iff.mp ha.eventually_analyticAt
  obtain ⟨r,hr,ht⟩ := Metric.mem_nhds_iff.mp hT
  refine mem_nhds_prod_iff.mpr ⟨_,inter_mem hS h,_,Metric.ball_mem_nhds _ hr,?_⟩
  rintro ⟨s,t⟩ ⟨⟨hs,he⟩,hv⟩
  have hf : AnalyticOnNhd ℂ (fun u => F (s,u)) (Metric.ball 0 r) :=
    fun u hu => (hp (show (s,u) ∈ S ×ˢ T from ⟨hs,ht hu⟩)).comp
      (analyticAt_const.prod analyticAt_id)
  exact hf.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (convex_ball _ _).isPreconnected (Metric.mem_ball_self hr) he hv

theorem slice_left {H : ℂ × ℂ → Prop} (h : ∀ᶠ p in 𝓝 (0,0), H p) :
    ∀ᶠ s in 𝓝 0, ∀ᶠ t in 𝓝 0, H (s,t) := by
  obtain ⟨S,hS,T,hT,hp⟩ := mem_nhds_prod_iff.mp h
  exact Eventually.mono hS fun s hs => Eventually.mono hT fun t ht => hp ⟨hs,ht⟩

theorem slice_right {H : ℂ × ℂ → Prop} (h : ∀ᶠ p in 𝓝 (0,0), H p) :
    ∀ᶠ t in 𝓝 0, ∀ᶠ s in 𝓝 0, H (s,t) := by
  obtain ⟨S,hS,T,hT,hp⟩ := mem_nhds_prod_iff.mp h
  exact Eventually.mono hT fun t ht => Eventually.mono hS fun s hs => hp ⟨hs,ht⟩

end
end ZilberPink.CurveMatch
