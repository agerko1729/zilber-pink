import ZilberPink.LegendreGraphShift
import ZilberPink.LegendreSimpleBranch

/-!
# Finding a simple point with the same polynomial vanishing ideal
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates UpperCharts

open MvPolynomial PlaneGraph

variable {x : ℂ} {y : ℂ → ℂ}

theorem PlaneGraph.near_ideal (ha : AnalyticAt ℂ y 0) :
    ∀ᶠ u in 𝓝 0, ∀ q : MvPolynomial (Fin 2) ℂ,
      (∀ᶠ t in 𝓝 0, eval ![x+t,y t] q = 0) ↔ ∀ᶠ t in 𝓝 0, eval ![x+u+t,y (u+t)] q = 0 := by
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp (analytic_point (x := x) ha).eventually_analyticAt
  filter_upwards [Metric.ball_mem_nhds (0:ℂ) hr] with u hu q
  let f := fun t => eval ![x+t,y t] q
  have hq : AnalyticOnNhd ℂ f (Metric.ball 0 r) := fun t ht =>
    AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp (he ht)) q
  have h {a b : ℂ} (ha : a ∈ Metric.ball 0 r) (hb : b ∈ Metric.ball 0 r)
      (hh : ∀ᶠ t in 𝓝 a, f t = 0) : ∀ᶠ t in 𝓝 b, f t = 0 := by
    have hd := hq.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const (convex_ball _ _).isPreconnected ha hh
    filter_upwards [Metric.isOpen_ball.mem_nhds hb] with t ht
    exact hd ht
  have hh : (∀ᶠ t in 𝓝 0, f t = 0) ↔ ∀ᶠ t in 𝓝 u, f t = 0 :=
    ⟨h (Metric.mem_ball_self hr) hu,h hu (Metric.mem_ball_self hr)⟩
  simpa only [f,add_assoc] using hh.trans (translate u)

theorem Corresponds.recenter (h : Corresponds x y) (hx : x ∉ twice) (hy : y 0 ∉ twice)
    (ha : AnalyticAt ℂ y 0) {p : MvPolynomial (Fin 2) ℂ} (hp : p ≠ 0) (he : ∀ᶠ t in 𝓝 0, eval ![x+t,y t] p = 0) :
    ∃ (u : ℂ) (Y : ℂ → ℂ) (q : MvPolynomial (Fin 2) ℂ),
      u ∉ twice ∧ Y 0 ∉ twice ∧ AnalyticAt ℂ Y 0 ∧ Corresponds u Y ∧
      (∀ᶠ t in 𝓝 0, eval ![u+t,Y t] q = 0) ∧ eval ![u,Y 0] (pderiv 1 q) ≠ 0 ∧
      ∀ r : MvPolynomial (Fin 2) ℂ, (∀ᶠ t in 𝓝 0, eval ![x+t,y t] r = 0) ↔
        ∀ᶠ t in 𝓝 0, eval ![u+t,Y t] r = 0 := by
  obtain ⟨q,hq,hf⟩ := frequently_simple hp he
  obtain ⟨u,hn,⟨hu,hv,hh⟩,ht,hb⟩ := (hf.and_eventually
    ((h.near hx hy ha).and (ha.eventually_analyticAt.and (near_ideal (x := x) ha)))).exists
  refine ⟨x+u,fun t => y (u+t),q,hu,by simpa using hv,?_,hh,(hb q).mp hq,by simpa using hn,hb⟩
  have ht' : AnalyticAt ℂ y (u+0) := by simpa using ht
  exact ht'.comp (analyticAt_const.add analyticAt_id)

end
end ZilberPink.Legendre
