import ZilberPink.LegendreAutRational
import ZilberPink.LegendreAutBranch
import ZilberPink.PeriodSquareProper

/-!
# Conjugate period graphs on the twice-punctured plane
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates UpperCharts

open MvPolynomial PlaneGraph
namespace PeriodSquare.Graph

variable (G : Graph)

private theorem off (σ : ℂ ≃+* ℂ) {x : ℂ} (h : x ∉ twice) : σ x ∉ twice := by
  simp only [twice,Finset.mem_insert,Finset.mem_singleton,not_or] at h ⊢
  exact ⟨(map_ne_zero σ).mpr h.1,fun e => h.2 (σ.injective (e.trans (map_one σ).symm))⟩

theorem conjugate_marked (hc : Corresponds G.x G.y) (σ : ℂ ≃+* ℂ) :
    ∃ H : Graph, H.x = σ G.x ∧ H.y 0 = σ (G.y 0) ∧ Corresponds H.x H.y ∧
      (∀ n, iteratedDeriv n H.y 0 = σ (iteratedDeriv n G.y 0)) ∧
      ∀ p, G.Vanishes p ↔ H.Vanishes (p.map σ.toRingHom) := by
  obtain ⟨Y,ha,h₀,hd,he,hp⟩ := hc.conjugate_at_center G.hx G.hy G.analytic σ
  exact ⟨⟨σ G.x,Y,off σ G.hx,h₀.symm ▸ off σ G.hy,ha⟩,rfl,h₀,hd,he,hp⟩

theorem rational_from_simple (hc : Corresponds G.x G.y) {p : Poly} (hp : p ≠ 0) (hg : G.Vanishes p)
    (h : ∀ (H : Graph), H.hull = G.hull → Corresponds H.x H.y → ∀ q, H.Vanishes q →
      eval ![H.x,H.y 0] (pderiv 1 q) ≠ 0 → H.Rational) : G.Rational := by
  obtain ⟨q,hq,hf⟩ := frequently_simple hp hg
  obtain ⟨u,hn,⟨hu,hv,hh⟩,ht,hb,hr⟩ := (hf.and_eventually
    ((hc.near G.hx G.hy G.analytic).and (G.analytic.eventually_analyticAt.and
      ((near_ideal (x := G.x) G.analytic).and (RationalCorresponds.recover G.hx G.hy G.analytic))))).exists
  have ht' : AnalyticAt ℂ G.y (u+0) := by simpa using ht
  let H : Graph := ⟨G.x+u,fun t => G.y (u+t),hu,by simpa using hv,ht'.comp (analyticAt_const.add analyticAt_id)⟩
  have he : H.hull = G.hull := by
    have he' : ∀ r, G.Vanishes r ↔ H.Vanishes r := hb
    simp only [hull,he']
  exact hr hu hv (h H he hh q ((hb q).mp hq) (by simpa [H] using hn))

end PeriodSquare.Graph
end
end ZilberPink.Legendre
