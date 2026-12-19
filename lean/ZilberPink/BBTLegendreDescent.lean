import ZilberPink.CurveParameter

/-!
# Holomorphic descent along a locally open map of complex curves

The possible ramification at the center gives a removable singularity.
-/

namespace ZilberPink.ComplexGerms

open Filter Set
open scoped Topology

theorem analyticAt_of_comp_open_curve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : ℂ → E} {g : ℂ → ℂ} {x : ℂ} (hg : AnalyticAt ℂ g x)
    (hm : map g (𝓝 x) = 𝓝 (g x)) (hf : AnalyticAt ℂ (f ∘ g) x) : AnalyticAt ℂ f (g x) := by
  have hc : ContinuousAt f (g x) := by
    change map f (𝓝 (g x)) ≤ 𝓝 (f (g x))
    rw [← hm,map_map]
    exact hf.continuousAt.tendsto
  rcases hg.deriv.eventually_eq_zero_or_eventually_ne_zero with hd | hd
  · obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (hg.eventually_analyticAt.and hd)
    have he : ∀ᶠ y in 𝓝 (g x), y = g x := by
      rw [← hm,eventually_map]
      filter_upwards [Metric.ball_mem_nhds x hr] with y hy
      exact Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
        (fun _ h => (hb h).1.differentiableAt.differentiableWithinAt) (fun _ h => (hb h).2)
        hy (Metric.mem_ball_self hr)
    obtain ⟨y,hy,he⟩ := (eventually_mem_nhdsWithin.and (he.filter_mono
      (nhdsWithin_le_nhds : 𝓝[≠] (g x) ≤ 𝓝 (g x)))).exists
    exact (hy he).elim
  have he : ∀ᶠ y in 𝓝 (g x), y ≠ g x → DifferentiableAt ℂ f y := by
    rw [← hm,eventually_map]
    filter_upwards [hg.eventually_analyticAt,hf.eventually_analyticAt,eventually_nhdsWithin_iff.mp hd]
      with y ha hb hn hy
    exact ((analyticAt_comp_iff_of_deriv_ne_zero ha (hn fun h => hy (congrArg g h))).mp hb).differentiableAt
  exact Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    (eventually_nhdsWithin_iff.mpr he) hc

end ZilberPink.ComplexGerms
