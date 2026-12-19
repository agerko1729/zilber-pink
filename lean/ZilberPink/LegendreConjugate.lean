import ZilberPink.LegendreGraphConjugacy
import ZilberPink.LegendreGraphWedge

/-!
# Arithmetic conjugation of an algebraic elliptic correspondence

Conjugate the coefficients and initial point of a polynomial
with a simple vertical root. The resulting analytic branch
satisfies each conjugate polynomial relation. The elliptic
systems give a projective relation in their actual Betti frames.
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates UpperCharts

open MvPolynomial OrbitDescent.Jet

private theorem conjugate_off (σ : ArithmeticAut) {x : ℂ} (hx : x ∉ twice) : σ x ∉ twice := by
  simp only [twice,Finset.mem_insert,Finset.mem_singleton,not_or] at hx ⊢
  exact ⟨(map_ne_zero σ).mpr hx.1,fun h => hx.2 (σ.injective (h.trans (map_one σ).symm))⟩

theorem Corresponds.conjugate {x : ℂ} {y : ℂ → ℂ} (h : Corresponds x y)
    (hx : x ∉ twice) (hy : y 0 ∉ twice) (ha : AnalyticAt ℂ y 0) {p : MvPolynomial (Fin 2) ℂ}
    (he : ∀ᶠ t in 𝓝 0, eval ![x+t,y t] p = 0) (hn : eval ![x,y 0] (pderiv 1 p) ≠ 0)
    (σ : ArithmeticAut) :
    ∃ Y : ℂ → ℂ, AnalyticAt ℂ Y 0 ∧ Y 0 = σ (y 0) ∧ deriv Y 0 = σ (deriv y 0) ∧
      Corresponds (σ x) Y ∧ ∀ q : MvPolynomial (Fin 2) ℂ,
        (∀ᶠ t in 𝓝 0, eval ![x+t,y t] q = 0) ↔ ∀ᶠ t in 𝓝 0, eval ![σ x+t,Y t] (q.map σ.toRingHom) = 0 := by
  obtain ⟨Y,hY,h₀,H⟩ := PlaneGraph.exists_conjugate σ ha he hn
  refine ⟨Y,hY,h₀,((H.equation 1).start H.start).symm,?_,fun q =>
    ((RationalPair.polynomial σ.toRingEquiv _ _ q).germPair H).zero_iff⟩
  have hu : RationalPair σ.toRingEquiv (PlaneGraph.point x y) (PlaneGraph.point (σ x) Y)
      (fun t => x+t) (fun t => σ x+t) := RationalPair.coord 0
  have hv : RationalPair σ.toRingEquiv (PlaneGraph.point x y) (PlaneGraph.point (σ x) Y) y Y :=
    RationalPair.coord 1
  obtain ⟨T,hT,hm⟩ := h
  have hh := PlaneGraph.transfer H hu hv (by simpa using hx) hy (by simpa using conjugate_off σ hx)
    (h₀.symm ▸ conjugate_off σ hy) hT (by simpa only [add_zero] using hm)
  simpa only [Corresponds,add_zero] using hh

end
end ZilberPink.Legendre
