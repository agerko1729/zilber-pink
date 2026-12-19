import ZilberPink.LegendreAutRational
import ZilberPink.PeriodSquarePiece
import ZilberPink.CorrespondenceRankEquation
import ZilberPink.CorrespondenceRank

/-!
# Projective rigidity on an algebraic branch forces a rational period match
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates AffineLine

namespace PeriodSquare

open MvPolynomial
namespace Graph

variable (G : Graph)

theorem rational_of_simple (h : Corresponds G.x G.y) {p : Poly} (hp : G.Vanishes p)
    (hn : eval ![G.x,G.y 0] (pderiv 1 p) ≠ 0) : G.Rational := by
  obtain ⟨P⟩ := plane.exists_smoothPiece G.variety
  let f := G.fstParam P
  let g := G.sndParam P
  have hd : ∀ᶠ t in 𝓝 0, eval (G.values t) (pderiv 1 p) ≠ 0 := by
    have hc := (MvPolynomial.continuous_eval (pderiv 1 p)).continuousAt.comp G.analytic_values.continuousAt
    apply hc.eventually_ne
    simpa only [comp_apply,values,add_zero] using hn
  have hs := RationalCorresponds.recover G.hx G.hy G.analytic
  obtain ⟨t,⟨hi,⟨hx,hy,hc⟩,ha,hd,he,hs⟩,a,hv⟩ := G.visits P
    (G.near_pt.and ((h.near G.hx G.hy G.analytic).and
      (G.analytic.eventually_analyticAt.and (hd.and ((PlaneGraph.near_ideal (x := G.x) G.analytic).and hs)))))
  let Y := fun z : ℂ => G.y (t+z)
  have h₀ : Y 0 = G.y t := congrArg G.y (add_zero t)
  let R : Graph := ⟨G.x+t,Y,hx,h₀.symm ▸ hy,ha.comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero t)⟩
  have hu : f.f a = G.x+t := (congrArg (fun z : Plane => coord z.fst) hv).trans hi.1
  have hw : g.f a = Y 0 := ((congrArg (fun z : Plane => coord z.snd) hv).trans hi.2).trans h₀.symm
  have hm : P.B.M.Near a (fun u => g.f u = Y (f.f u - f.f a)) := by
    apply PlaneGraph.graph_of_equation (y := Y) (p := p) (A := f) (B := g) R.analytic hw.symm
    · rw [hu]
      exact (he p).mp hp
    · rw [hu,h₀]
      exact hd
    apply (P.B.M.eventually_point_iff a (fun z => eval ![f.f z,g.f z] p = 0)).mp
    exact Eventually.of_forall fun w => G.piece_lands P (P.B.M.value w) p hp
  have hR : R.Rational := by
    have ht := rational_of_corresponds P.B.smooth (G.varies P a) hm
      (show Corresponds (f.f a) Y from hu.symm ▸ hc)
    rwa [hu] at ht
  exact hs hx hy hR

end Graph

end PeriodSquare
end
end ZilberPink.Legendre
