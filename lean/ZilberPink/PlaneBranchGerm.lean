import ZilberPink.CorrespondenceRankEquation

/-! Uniqueness and continuation of a simple root along a path of roots. -/

namespace ZilberPink.PlaneBranch

open Coordinates Set Function Filter
open scoped Topology
noncomputable section

open Legendre.PlaneGraph MvPolynomial

abbrev Poly := MvPolynomial (Fin 2) ℂ

structure Branch (p : Poly) (x y : ℂ) (L : ℂ → ℂ) : Prop where
  analytic : AnalyticAt ℂ L x
  value : L x = y
  solves : ∀ᶠ t in 𝓝 x, eval ![t,L t] p = 0

variable {p : Poly} {x y : ℂ} {L K : ℂ → ℂ}

theorem exists_branch (he : eval ![x,y] p = 0) (hd : eval ![x,y] (pderiv 1 p) ≠ 0) :
    ∃ L, Branch p x y L := by
  obtain ⟨Y,hY,h₀,hs⟩ := exists_graph p he hd
  have ha : AnalyticAt ℂ (fun z : ℂ => z-x) x := analyticAt_id.sub analyticAt_const
  have ht : Tendsto (fun z : ℂ => z-x) (𝓝 x) (𝓝 0) := by simpa using ha.continuousAt.tendsto
  refine ⟨fun z => Y (z-x),hY.comp_of_eq ha (sub_self x),by simpa using h₀,?_⟩
  filter_upwards [ht.eventually hs] with z hz
  simpa using hz

theorem Branch.graph (h : Branch p x y L) (hd : eval ![x,y] (pderiv 1 p) ≠ 0) :
    ∀ᶠ z : ℂ × ℂ in 𝓝 (x,y), eval ![z.1,z.2] p = 0 → L z.1 = z.2 := by
  have ha : AnalyticAt ℂ (fun z : ℂ => x+z) 0 := analyticAt_const.add analyticAt_id
  have ht : Tendsto (fun z : ℂ => x+z) (𝓝 0) (𝓝 x) := by simpa using ha.continuousAt.tendsto
  have h₁ : AnalyticAt ℂ (fun z => L (x+z)) 0 := (show AnalyticAt ℂ L (x+0) by simpa using h.analytic).comp ha
  have hh := simple_graph_iff h₁ (ht.eventually h.solves) (by simpa only [add_zero,h.value] using hd)
  simp only [add_zero,h.value,add_sub_cancel] at hh
  exact hh.mono fun _ hz he => (hz.mp he).symm

theorem Branch.unique (h : Branch p x y L) (h' : Branch p x y K) (hd : eval ![x,y] (pderiv 1 p) ≠ 0) :
    L =ᶠ[𝓝 x] K := by
  have ht : Tendsto (fun z => (z,K z)) (𝓝 x) (𝓝 (x,y)) := by
    simpa only [id_eq,h'.value] using (continuousAt_id.prodMk h'.analytic.continuousAt).tendsto
  exact ((ht.eventually (h.graph hd)).and h'.solves).mono fun _ hz => hz.1 hz.2

theorem continuation {T : Type} [TopologicalSpace T] {a b : T → ℂ} (ha : Continuous a) (hb : Continuous b)
    (he : ∀ t, eval ![a t,b t] p = 0) (hd : ∀ t, eval ![a t,b t] (pderiv 1 p) ≠ 0) :
    ∃ L : T → ℂ → ℂ, (∀ t, Branch p (a t) (b t) (L t)) ∧
      ∀ t, ∀ᶠ u in 𝓝 t, L t =ᶠ[𝓝 (a u)] L u := by
  choose L hL using fun t => exists_branch (he t) (hd t)
  refine ⟨L,hL,fun t => ?_⟩
  filter_upwards [(ha.tendsto t).eventually (hL t).analytic.eventually_analyticAt,
    (ha.tendsto t).eventually (hL t).solves.eventually_nhds,
    ((ha.prodMk hb).tendsto t).eventually ((hL t).graph (hd t))] with u hu hs hv
  exact Branch.unique ⟨hu,hv (he u),hs⟩ (hL u) (hd u)

end
end ZilberPink.PlaneBranch
