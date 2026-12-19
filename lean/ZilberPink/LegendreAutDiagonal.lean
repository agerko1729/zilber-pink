import ZilberPink.LegendreAutGraph
import ZilberPink.LegendreAutFixed
import ZilberPink.PeriodSquareQuadratic

/-!
# Diagonal intersections and conjugation of quadratic elliptic periods
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates UpperCharts

open MvPolynomial PlaneGraph
namespace PeriodSquare

theorem Graph.exceptional_of_fixed (G : Graph) (h : G.Rational) (hd : G.y 0 = G.x)
    (hn : ¬ G.Vanishes (X 0 - X 1)) : G.x ∈ exceptional := by
  apply RationalCorresponds.fixed h G.hx G.analytic hd
  intro he
  apply hn
  filter_upwards [he] with t ht
  simp [Graph.values,ht]

variable (h : ∀ (H : Graph), Corresponds H.x H.y → ∀ q, H.Vanishes q →
    eval ![H.x,H.y 0] (pderiv 1 q) ≠ 0 → H.Rational)

include h in
theorem Graph.exists_conjugate_rational (G : Graph) (hr : G.Rational) (σ : ℂ ≃+* ℂ) :
    ∃ H : Graph, H.x = σ G.x ∧ H.y 0 = σ (G.y 0) ∧ H.Rational ∧
      (∀ n, iteratedDeriv n H.y 0 = σ (iteratedDeriv n G.y 0)) ∧
      ∀ p, G.Vanishes p ↔ H.Vanishes (p.map σ.toRingHom) := by
  obtain ⟨H,hx,hy,hc,hd,he⟩ := G.conjugate_marked (G.corresponds hr) σ
  obtain ⟨p,hp,hv⟩ := G.exists_polynomial hr
  have hn : p.map σ.toRingHom ≠ 0 := fun hu =>
    hp (MvPolynomial.map_injective _ σ.injective (hu.trans (map_zero _).symm))
  exact ⟨H,hx,hy,H.rational_from_simple hc hn ((he p).mp hv) (fun Q _ => h Q),hd,he⟩

include h in
theorem exceptional_conjugate {x : ℂ} (hx : x ∈ exceptional) (σ : ℂ ≃+* ℂ) :
    σ x ∈ exceptional := by
  obtain ⟨G,h₁,h₂,hr,hn⟩ := graph_of_exceptional hx
  obtain ⟨H,hx',hy,hc,_,he⟩ := Graph.exists_conjugate_rational h G hr σ
  rw [h₁] at hx'
  rw [h₂] at hy
  rw [← hx']
  apply H.exceptional_of_fixed hc (hy.trans hx'.symm)
  intro hu
  apply hn
  apply (he _).mpr
  simpa only [map_sub,MvPolynomial.map_X] using hu

end PeriodSquare
end
end ZilberPink.Legendre
