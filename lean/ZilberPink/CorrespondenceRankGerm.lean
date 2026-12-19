import ZilberPink.LegendreMatch
import ZilberPink.UpperCharts
import ZilberPink.GermAnalytic

/-!
# Local persistence of analytic period identities
-/

namespace ZilberPink.Legendre

open Coordinates Set Filter Function
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n} {x : X}

private theorem near_identity (L : M.LocalPlot univ x d) {f g : X → ℂ}
    (hf : AnalyticAt ℂ (f ∘ L.g) 0) (hg : AnalyticAt ℂ (g ∘ L.g) 0) :
    M.Near x (fun y => M.Near y (fun z => f z = g z) ↔ M.Near x (fun z => f z = g z)) := by
  by_cases he : M.Near x (fun z => f z = g z)
  · exact he.near.mono fun _ h => iff_of_true h he
  obtain ⟨ε,hε,ha⟩ := Metric.mem_nhds_iff.mp (hf.eventually_analyticAt.and hg.eventually_analyticAt)
  let B := Metric.ball (0 : Vec d) ε
  have h₁ : AnalyticOnNhd ℂ (f ∘ L.g) B := fun _ h => (ha h).1
  have h₂ : AnalyticOnNhd ℂ (g ∘ L.g) B := fun _ h => (ha h).2
  apply L.near_of_eventually
  filter_upwards [Metric.ball_mem_nhds (0 : Vec d) hε,L.plot.eventually_plot] with t ht hp
  refine iff_of_false ?_ he
  intro hy
  have h : ∀ᶠ v in 𝓝 (0 : Vec d), f (L.g (t+v)) = g (L.g (t+v)) :=
    hp.eventually_of_near (P := fun z => f z = g z) (by simpa only [add_zero] using hy)
  have hc : Tendsto (fun s : Vec d => s - t) (𝓝 t) (𝓝 0) := by
    simpa using (continuous_id.sub continuous_const : Continuous (fun s : Vec d => s-t)).tendsto t
  have hh : f ∘ L.g =ᶠ[𝓝 t] g ∘ L.g := by
    filter_upwards [hc.eventually h] with w hw
    simpa only [comp_apply,add_sub_cancel] using hw
  have hu := h₁.eqOn_of_preconnected_of_eventuallyEq h₂ (convex_ball _ _).isPreconnected ht hh
  exact he (L.near_of_eventually (Eventually.mono (Metric.ball_mem_nhds _ hε) fun _ hz => hu hz))

variable (A B : UpperCharts M) (T : Mat 2)

def MatchGerm (i x : X) : Prop := M.Near x (fun z => Matches T (A.value i z) (B.value i z))

theorem near_matchGerm (L : M.LocalPlot univ x d) :
    M.Near x (fun y => MatchGerm A B T x y ↔ MatchGerm A B T x x) := by
  have ha := A.analytic x d L.g L.plot (by rw [L.center];exact A.covers x)
  have hb := B.analytic x d L.g L.plot (by rw [L.center];exact B.covers x)
  apply near_identity L (f := fun z => T 0 0 * A.value x z + T 0 1)
    (g := fun z => B.value x z * (T 1 0 * A.value x z + T 1 1))
  · exact (analyticAt_const.mul ha).add analyticAt_const
  exact hb.mul ((analyticAt_const.mul ha).add analyticAt_const)

theorem continuousAt_marked_value (L : M.LocalPlot univ x d) :
    ContinuousAt (A.value x ∘ M.value) (M.point x) :=
  (ProjectiveModel.GermAnalytic.of_plot L (A.analytic x d L.g L.plot
    (by rw [L.center];exact A.covers x))).continuousAt

theorem period_pos_of_nonconstant [IrreducibleSpace X] (L : M.LocalPlot univ x d)
    (hn : ¬ M.Near x (fun z => A.value x z = A.value x x)) :
    0 < A.variation.data.p (whole X) := by
  apply A.period_pos (i := x) L.plot (by rw [L.center];exact A.covers x)
  intro he
  rw [L.center] at he
  exact hn (L.near_of_eventually he)

end
end ZilberPink.Legendre
