import ZilberPink.OGDirections
import ZilberPink.CompactCurve
import ZilberPink.FlatFlag
import ZilberPink.SPModelObj
import ZilberPink.ComplexPoints

/-!
# Simultaneous variation of two analytic functions along a disk
-/

namespace ZilberPink.Coordinates.DualLie

open Function Set Filter
open scoped Topology
noncomputable section

private theorem punctured_deriv {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hn : ¬ ∀ᶠ t in 𝓝 (0 : ℂ), f t = f 0) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), deriv f t ≠ 0 := by
  refine hf.deriv.eventually_eq_zero_or_eventually_ne_zero.resolve_left (fun h => ?_)
  obtain ⟨s,hs,he⟩ := Metric.mem_nhds_iff.mp (hf.eventually_analyticAt.and h)
  apply hn
  filter_upwards [Metric.ball_mem_nhds _ hs] with t ht
  exact Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
    (fun _ hu => (he hu).1.differentiableAt.differentiableWithinAt)
    (fun _ hu => (he hu).2) ht (Metric.mem_ball_self hs)

theorem exists_disk {A : ModelObj} {f g : A.X → ℂ} {x : A.X}
    (hf : ∀ {d : ℕ} {u : Vec d → A.X}, A.M.Plot u → AnalyticAt ℂ (f ∘ u) 0)
    (hg : ∀ {d : ℕ} {u : Vec d → A.X}, A.M.Plot u → AnalyticAt ℂ (g ∘ u) 0)
    (hn : ¬ A.M.Near x (fun y => f y = f x ∨ g y = g x))
    {H : A.X → Prop} (hH : A.M.Near x H) :
    ∃ (c : ℂ → A.X) (p : ℂ), ContinuousAt (A.M.point ∘ c) p ∧ H (c p) ∧
      AnalyticAt ℂ (f ∘ c) p ∧ deriv (f ∘ c) p ≠ 0 ∧
      AnalyticAt ℂ (g ∘ c) p ∧ deriv (g ∘ c) p ≠ 0 := by
  obtain ⟨L⟩ := A.smooth.2.exists_local_plot x
  let d := (Order.height (whole A.X)).toNat
  let F := fun t : Vec d => (f (L.g t) - f x) * (g (L.g t) - g x)
  have ha : AnalyticAt ℂ F 0 := ((hf L.plot).sub analyticAt_const).mul ((hg L.plot).sub analyticAt_const)
  obtain ⟨v,hv⟩ : ∃ v : Vec d, ¬ ∀ᶠ z : ℂ in 𝓝 0, F (z • v) = 0 := by
    by_contra! h
    apply hn
    apply L.near_of_eventually
    filter_upwards [OrbitDescent.Jet.germ_of_directions ha (fun v _ => h v)] with t ht
    exact (mul_eq_zero.mp ht).imp sub_eq_zero.mp sub_eq_zero.mp
  let c := fun z : ℂ => L.g (z • v)
  have hc : c 0 = x := by simp only [c,zero_smul,L.center]
  have h₁ : AnalyticAt ℂ (f ∘ c) 0 := OrbitDescent.Jet.along_analytic (hf L.plot) v
  have h₂ : AnalyticAt ℂ (g ∘ c) 0 := OrbitDescent.Jet.along_analytic (hg L.plot) v
  have he : ∀ᶠ t in 𝓝[≠] (0:ℂ), deriv (f ∘ c) t ≠ 0 := punctured_deriv h₁ (by
    intro h
    apply hv
    filter_upwards [h] with z hz
    exact mul_eq_zero.mpr (.inl (sub_eq_zero.mpr (hz.trans (congrArg f hc)))))
  have hk : ∀ᶠ t in 𝓝[≠] (0:ℂ), deriv (g ∘ c) t ≠ 0 := punctured_deriv h₂ (by
    intro h
    apply hv
    filter_upwards [h] with z hz
    exact mul_eq_zero.mpr (.inr (sub_eq_zero.mpr (hz.trans (congrArg g hc)))))
  have hb : ∀ᶠ z in 𝓝 (0 : ℂ), ContinuousAt (A.M.point ∘ c) z ∧ H (c z) := by
    have hh : A.M.Near (L.g 0) H := by rwa [L.center]
    filter_upwards [(OrbitDescent.Jet.along_tendsto v).eventually L.plot.eventually_plot,
      (OrbitDescent.Jet.along_tendsto v).eventually (L.plot.eventually_of_near hh)] with t ht hy
    have hsub : ContinuousAt (fun z : Vec d => z - t • v) (t • v) := continuousAt_id.sub continuousAt_const
    have hp := ht.continuousAt_point.comp_of_eq hsub (sub_self (t • v))
    simp only [Function.comp_def,add_sub_cancel] at hp
    exact ⟨hp.comp (f:=fun z : ℂ => z • v) (continuousAt_id.smul continuousAt_const),hy⟩
  obtain ⟨p,⟨hu,hv'⟩,⟨⟨hb',hH'⟩,h₁'⟩,h₂'⟩ := ((he.and hk).and
    (((hb.and h₁.eventually_analyticAt).and h₂.eventually_analyticAt).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨c,p,hb',hH',h₁',hu,h₂',hv'⟩

end
end ZilberPink.Coordinates.DualLie
