import ZilberPink.GermAnalytic
import ZilberPink.LocalPeriodBound

/-! # Vanishing on a smooth source germ is locally constant -/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set Metric Function
open scoped Topology
variable {X : Type} [TopologicalSpace X] {n d m : ℕ} {M : ProjectiveModel X n} {x : X}
    {f g : X → Vec m}

theorem LocalPlot.near_germ_eq_iff (A : M.LocalPlot univ x d) (hf : M.GermAnalytic f x) (hg : M.GermAnalytic g x) :
    M.Near x (fun y => M.Near y (fun t => f t = g t) ↔ M.Near x (fun t => f t = g t)) := by
  by_cases h : M.Near x (fun t => f t = g t)
  · exact h.near.mono fun _ hy => iff_of_true hy h
  let F := f ∘ A.g
  let G := g ∘ A.g
  have hF : AnalyticAt ℂ F 0 := (A.center.symm ▸ hf).plot A.plot
  have hG : AnalyticAt ℂ G 0 := (A.center.symm ▸ hg).plot A.plot
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp (hF.eventually_analyticAt.and hG.eventually_analyticAt)
  have hF' : AnalyticOnNhd ℂ F (ball 0 r) := fun _ ht => (he ht).1
  have hG' : AnalyticOnNhd ℂ G (ball 0 r) := fun _ ht => (he ht).2
  refine (A.near_recenter (ball_mem_nhds 0 hr)).mono fun y hy => iff_of_false ?_ h
  intro hy'
  obtain ⟨ht,_,B,hB⟩ := hy (mem_univ _)
  let t := A.q (M.chart A.j y)
  have hh := B.plot.eventually_of_near (B.center.symm ▸ hy')
  rw [hB] at hh
  have ht' : Tendsto (fun s : Vec d => s-t) (𝓝 t) (𝓝 0) := by
    simpa using (continuous_id.sub continuous_const : Continuous (fun s : Vec d => s-t)).tendsto t
  have heq : F =ᶠ[𝓝 t] G := by
    filter_upwards [ht'.eventually hh] with s hs
    change F (t+(s-t)) = G (t+(s-t)) at hs
    rwa [add_sub_cancel] at hs
  have hu := hF'.eqOn_of_preconnected_of_eventuallyEq hG' (convex_ball _ _).isPreconnected ht heq
  exact h (A.near_of_eventually (Eventually.mono (ball_mem_nhds 0 hr) fun _ hw => hu hw))

end ZilberPink.Coordinates.ProjectiveModel
