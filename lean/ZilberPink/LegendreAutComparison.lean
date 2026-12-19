import ZilberPink.LegendreAutLine
import ZilberPink.LegendreAutScalar

/-!
# Algebraicity of rational elliptic Hodge maps in differential coordinates
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates UpperCharts

open PlaneGraph

private theorem match_curve {x y : ℂ} (hx : x ∉ twice) (hy : y ∉ twice) (T : Mat 2) (hd : T.det ≠ 0)
    (h : Matches T ((Patch.pick x).value x) ((Patch.pick y).value y)) :
    ∃ C : MatchCurve, C.x = x ∧ C.y 0 = y ∧ C.betti = T := by
  have hm := (wedge_iff (f := fun _ => x) (g := fun _ => y) analyticAt_const analyticAt_const hx hy T).mpr
    (.of_forall fun _ => h)
  obtain ⟨Y,ha,h₀,he⟩ := implicit_matching hx hy T 1 hd (by simp) hm.self_of_nhds
  exact ⟨⟨x,Y,hx,h₀.symm ▸ hy,ha,T,1,hd,by simp,he⟩,rfl,h₀,by simp [MatchCurve.betti]⟩

theorem algebraic_deRhamMap {x y : ℂ} (hx : x ∉ twice) (hy : y ∉ twice) (ha : IsAlgebraic ℚ x)
    (e : RationalChange 2) (h : Matches e.l ((Patch.pick x).value x) ((Patch.pick y).value y)) :
    ∀ i j, IsAlgebraic ℚ (deRhamMap x y e.l i j) := by
  obtain ⟨C,h₁,h₂,h₃⟩ := match_curve hx hy e.l e.det_left_ne_zero h
  have hr : C.graph.Rational := ⟨e,h₃ ▸ C.betti_matches⟩
  have hb : IsAlgebraic ℚ y := ((show PeriodMatch x y from ⟨e,h⟩).algebraic_iff hx hy).mp ha
  have hd : (deRhamMap x y e.l).det ≠ 0 := by
    rw [deRhamMap,Matrix.det_mul,Matrix.det_mul,Matrix.det_nonsing_inv,Ring.inverse_eq_inv]
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero (PlaneGraph.det_frame hy)) e.det_left_ne_zero) (PlaneGraph.det_frame hx)
  apply algebraic_of_proportional _ hd (det_deRhamMap_fixed hx hy e ha hb)
  intro σ
  simpa only [h₁,h₂,h₃] using C.conjugate_proportional hr (h₁.symm ▸ ha) σ

end
end ZilberPink.Legendre
