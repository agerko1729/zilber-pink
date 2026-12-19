import ZilberPink.PeriodSquarePlane
import ZilberPink.LegendreRecenter

/-!
# Zariski closure of an analytic graph germ on the twice-punctured square
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates AffineLine

namespace PeriodSquare

open MvPolynomial

structure Graph where
  x : ℂ
  y : ℂ → ℂ
  hx : x ∉ twice
  hy : y 0 ∉ twice
  analytic : AnalyticAt ℂ y 0

namespace Graph

variable (G : Graph)

def center : Plane := ⟨of G.x G.hx,of (G.y 0) G.hy⟩

def pt (t : ℂ) : Plane :=
  if h : G.x+t ∉ twice ∧ G.y t ∉ twice then ⟨of (G.x+t) h.1,of (G.y t) h.2⟩ else G.center

def values (t : ℂ) : Vec 2 := ![G.x+t,G.y t]

def Vanishes (q : Poly) : Prop := ∀ᶠ t in 𝓝 0, eval (G.values t) q = 0

def hull : Set Plane := {a | ∀ q, G.Vanishes q → a ∈ zeros q}

theorem closed_hull : IsClosed G.hull := by
  simp only [hull,setOf_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => closed_zeros _

theorem mem_hull : G.center ∈ G.hull := by
  intro q h
  change eval ![G.x,G.y 0] q = 0
  simpa only [values,add_zero] using h.self_of_nhds

theorem analytic_values : AnalyticAt ℂ G.values 0 := PlaneGraph.analytic_point G.analytic

theorem near_pt : ∀ᶠ t in 𝓝 0, coord (G.pt t).fst = G.x+t ∧ coord (G.pt t).snd = G.y t := by
  have h₁ : Tendsto (fun t : ℂ => G.x+t) (𝓝 0) (𝓝 G.x) := by
    simpa using ((continuous_const.add continuous_id : Continuous (fun t : ℂ => G.x+t)).tendsto 0)
  have ho := twice.finite_toSet.isClosed.isOpen_compl
  filter_upwards [h₁.eventually (ho.mem_nhds G.hx),G.analytic.continuousAt.eventually (ho.mem_nhds G.hy)]
    with t h₁ h₂
  rw [pt,dif_pos (show G.x+t ∉ twice ∧ G.y t ∉ twice from ⟨h₁,h₂⟩)]
  exact ⟨rfl,rfl⟩

theorem coord_pt : coords ∘ G.pt =ᶠ[𝓝 0] G.values := by
  filter_upwards [G.near_pt] with t ht
  simp only [comp_apply,coords,values,ht.1,ht.2]

theorem lands : ∀ᶠ t in 𝓝 0, G.pt t ∈ G.hull := by
  filter_upwards [G.coord_pt,PlaneGraph.near_ideal (x := G.x) G.analytic] with t ht hi q hq
  change eval ((coords ∘ G.pt) t) q = 0
  rw [ht]
  simpa only [values,add_zero] using ((hi q).mp hq).self_of_nhds

end Graph

end PeriodSquare
end
end ZilberPink.Legendre
