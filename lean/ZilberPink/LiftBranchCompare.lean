import ZilberPink.LiftBranchOrder

/-!
# Persistence of two-branch obstruction along a Jacobian order stratum
-/

namespace ZilberPink.Coordinates.DomainQuotient

open ComplexGerms.LocalBranch Set Filter Function
open scoped Topology

variable {d e r k p : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {Γ : Subgroup (RationalChange r)} {D : Set (polarizedFrames w a Q)}
    {u : DomainQuotient Γ D} {x : Vec d} {y : Vec e}
    {f : Vec d → DomainQuotient Γ D} {g : Vec e → DomainQuotient Γ D} {Z : Set (DomainQuotient Γ D)}

private theorem persist {F G : Vec d → Vec k} (hf : AnalyticAt ℂ F x) (hg : AnalyticAt ℂ G x)
    (he : ¬ F =ᶠ[𝓝 x] G) : ∀ᶠ z in 𝓝 x, ¬ F =ᶠ[𝓝 z] G := by
  obtain ⟨s,hs,ha⟩ := Metric.mem_nhds_iff.mp (hf.eventually_analyticAt.and hg.eventually_analyticAt)
  have hF : AnalyticOnNhd ℂ F (Metric.ball x s) := fun _ h => (ha h).1
  have hG : AnalyticOnNhd ℂ G (Metric.ball x s) := fun _ h => (ha h).2
  filter_upwards [Metric.ball_mem_nhds _ hs] with z hz he'
  have ht := hF.eqOn_of_preconnected_of_eventuallyEq hG (convex_ball _ _).isPreconnected hz he'
  exact he (Eventually.mono (Metric.ball_mem_nhds _ hs) fun _ h => ht h)

theorem BadPair.near {m : ℕ} (h : BadPair p f x g y) (he : g y = f x)
    (hf : BranchAnalytic f x) (hg : BranchAnalytic g y)
    (hm : BranchOrder p m f x) (hn : ¬ BranchOrder p (m+1) f x) :
    ∀ᶠ t in 𝓝 (x,y), g t.2 = f t.1 → BranchFull p f t.1 → BranchOrder p m f t.1 →
      BadPair p f t.1 g t.2 := by
  obtain ⟨u,k,L,hx,h⟩ := h
  let F := L.coord ∘ f
  let G := L.coord ∘ g
  have hF : AnalyticAt ℂ F x := hf.2 L hx
  have hG : AnalyticAt ℂ G y := hg.2 L (he.symm ▸ hx)
  have he' : G y = F x := congrArg L.coord he
  have ht := hf.1.eventually (L.isOpen.mem_nhds hx)
  have hx' := continuous_fst.tendsto (x,y)
  have hy' := continuous_snd.tendsto (x,y)
  by_cases hh : Graph p F x
  · obtain ⟨q,hq,ψ,hψ,hh⟩ := hh
    change AnalyticAt ℂ ψ (q (F x)) at hψ
    have hne : ¬ G =ᶠ[𝓝 y] ψ ∘ (q ∘ G) := fun h' => h ⟨q,ψ,hq,hψ,hh,h'⟩
    have hp := persist hG ((hψ.comp hq).comp_of_eq hG he') hne
    have hq' := hF.continuousAt.eventually
      (hq.eventually_analyticAt.and (hq.continuousAt.eventually hψ.eventually_analyticAt))
    filter_upwards [hx'.eventually ht,hx'.eventually hF.eventually_analyticAt,hx'.eventually hq',
      hx'.eventually (eventually_eventually_nhds.mpr hh),hy'.eventually hG.eventually_analyticAt,
      hy'.eventually hp] with t ht hF hq' hh hG hp he hfull _
    exact ⟨u,k,L,ht,fun hc => hp (hc.transfers hF hG.continuousAt (hfull L ht)
      (congrArg L.coord he) hq'.1 hq'.2 hh)⟩
  have hn' : ¬ Thick p (m+1) F x := mt (branchOrder_iff L hx hf.1 hF _).mpr hn
  have hn'' : ∀ᶠ z in 𝓝 x, ¬ (Thick p m F z ∧ Graph p F z) :=
    not_frequently.mp (fun h' => hh (graph_of_frequent hF (hm L hx) hn' h'))
  filter_upwards [hx'.eventually ht,hx'.eventually hn''] with t ht hn _ _ hm
  exact ⟨u,k,L,ht,fun hc => hn ⟨hm L ht,hc.graph⟩⟩

end ZilberPink.Coordinates.DomainQuotient
