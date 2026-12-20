import ZilberPink.EllipticFactorPattern
import ZilberPink.CuspBalanceCurve
import ZilberPink.IsogenyHeightQuadratic

/-!
# Rational matches on the whole Zariski closure of a period germ
-/

namespace ZilberPink.Legendre

open Coordinates UpperCharts AffineLine Set Filter CM
open scoped Topology
noncomputable section

namespace PeriodSquare.Graph

theorem exists_atDet {G : Graph} (hr : G.Rational) : ∃ N, 0 < N ∧ G.hull ⊆ atDet N := by
  obtain ⟨e,he⟩ := hr
  let i := Patch.pick G.x
  let j := Patch.pick (G.y 0)
  have hi : G.x ∈ i.region := A.charts.covers G.center
  have hj : G.y 0 ∈ j.region := B.charts.covers G.center
  have ht : Tendsto (fun t : ℂ => G.x+t) (𝓝 0) (𝓝 G.x) := by
    simpa using (show ContinuousAt (fun t : ℂ => G.x+t) 0 by fun_prop).tendsto
  have hh : ∀ᶠ t in 𝓝 0, ∃ N : {k : ℕ // 0 < k}, G.pt t ∈ atDet N.val := by
    filter_upwards [he,G.near_pt,ht.eventually (i.isOpen.mem_nhds hi),
      G.analytic.continuousAt.eventually (j.isOpen.mem_nhds hj)] with t het hp h₁ h₂
    obtain ⟨_,n,hn,_,hw⟩ := IsogenyHeight.exists_boundedMatch (i.positive_value h₁) (j.positive_value h₂) ⟨e,het⟩
    refine ⟨⟨n,hn⟩,?_⟩
    change Correspondence n (jInvariant (coord (G.pt t).fst)) (jInvariant (coord (G.pt t).snd))
    rw [hp.1,hp.2]
    exact (correspondence_iff_periods hn h₁ h₂).mpr hw
  obtain ⟨n,hn⟩ := G.covered (fun n : {k : ℕ // 0 < k} => atDet n.val) (fun n => closed_atDet n.property) hh
  exact ⟨n,n.property,hn⟩

theorem match_of_mem_hull {G : Graph} (hr : G.Rational) {x : Plane} (hx : x ∈ G.hull) :
    PeriodMatch (coord x.fst) (coord x.snd) := by
  obtain ⟨N,hN,hs⟩ := exists_atDet hr
  exact (IsogenyHeight.periodMatch_iff_correspondence (coord_notMem _) (coord_notMem _)).mpr ⟨N,hN,hs hx⟩

end PeriodSquare.Graph

namespace Factors

variable {I X : Type} [TopologicalSpace X] {f : I → X → Space twice} {Y : Subvariety X} {u : I → ℂ}
    (h : Pattern f Y u) {x : X} (hx : x ∈ (Y : Set X))
include h hx

theorem Pattern.related {i j : I} (he : PeriodMatch (u i) (u j)) : PeriodMatch (values f x i) (values f x j) := by
  obtain ⟨G,hr,hg⟩ := h.curve i j he
  have hh := PeriodSquare.Graph.match_of_mem_hull hr (hg x hx)
  simpa only [values,edge] using hh

theorem Pattern.cm_of_representatives {k : ℕ} {v : Fin k → I}
    (hv : ∀ i, u i ∉ exceptional → ∃ j, PeriodMatch (u (v j)) (u i))
    (ht : ∀ j, values f x (v j) ∈ exceptional) : ∀ i, values f x i ∈ exceptional := by
  intro i
  by_cases hi : u i ∈ exceptional
  · rwa [h.fixed i hi x hx]
  obtain ⟨j,hj⟩ := hv i hi
  exact IsogenyHeight.exceptional_of_match (ht j) (coord_notMem _) (h.related hx hj)

end Factors
end
end ZilberPink.Legendre
