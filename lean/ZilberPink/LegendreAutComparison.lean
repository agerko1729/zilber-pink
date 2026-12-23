import ZilberPink.LegendreAutLine
import ZilberPink.LegendreAutDet
import ZilberPink.LegendreAutMap
import ZilberPink.OCBasis

/-!
# Algebraicity of rational elliptic Hodge maps in differential coordinates
-/

/-!
## Recovering the scalar in differential coordinates
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates UpperCharts

open PlaneGraph

theorem det_deRhamMap {x y : ℂ} (hx : x ∉ twice) (hy : y ∉ twice) (T : Mat 2) :
    (deRhamMap x y T).det = T.det * (y*(1-y)) / (x*(1-x)) := by
  have he : x*(1-x)*(PlaneGraph.frame x x).det = y*(1-y)*(PlaneGraph.frame y y).det :=
    ((Patch.pick x).weighted_det (mem_pick hx)).trans ((Patch.pick y).weighted_det (mem_pick hy)).symm
  have hx' : x ≠ 0 ∧ x ≠ 1 := by simpa [twice] using hx
  rw [deRhamMap,Matrix.det_mul,Matrix.det_mul,Matrix.det_nonsing_inv,Ring.inverse_eq_inv]
  field_simp [hx'.1,sub_ne_zero.mpr hx'.2.symm,PlaneGraph.det_frame hy]
  linear_combination T.det * he

theorem det_deRhamMap_fixed {x y : ℂ} (hx : x ∉ twice) (hy : y ∉ twice) (e : RationalChange 2)
    (ha : IsAlgebraic ℚ x) (hb : IsAlgebraic ℚ y) (σ : ArithmeticAut) :
    σ (deRhamMap x y e.l).det = (deRhamMap x y e.l).det := by
  have hh (i j : Fin 2) : σ (e.l i j) = e.l i j := by
    obtain ⟨q,hq⟩ := e.l_rat i j
    rw [← hq,map_ratCast]
  simp only [det_deRhamMap hx hy,Matrix.det_fin_two,map_div₀,map_mul,map_sub,map_one,σ.fix ha,σ.fix hb,hh]

theorem algebraic_of_proportional (A : Mat 2) (ha : A.det ≠ 0)
    (hf : ∀ σ : ArithmeticAut, σ A.det = A.det)
    (hp : ∀ σ : ArithmeticAut, ∃ c : ℂ, σ.toRingHom.mapMatrix A = c • A) (i j : Fin 2) :
    IsAlgebraic ℚ (A i j) := by
  apply algebraic_of_countable_orbit
  apply ((countable_singleton (-A i j)).insert (A i j)).mono
  rintro _ ⟨σ,rfl⟩
  obtain ⟨c,hc⟩ := hp σ
  have hh := congrArg Matrix.det hc
  rw [← RingHom.map_det,Matrix.det_smul,Fintype.card_fin] at hh
  change σ A.det = c^2*A.det at hh
  have hk : c^2 = 1 := mul_right_cancel₀ ha (hh.symm.trans ((hf σ).trans (one_mul _).symm))
  have he : σ (A i j) = c * A i j := congrArg (fun T : Mat 2 => T i j) hc
  have hz : (c-1)*(c+1) = 0 := by linear_combination hk
  rcases mul_eq_zero.mp hz with h | h
  · left
    simpa only [sub_eq_zero.mp h,one_mul] using he
  · right
    rw [mem_singleton_iff]
    simpa only [eq_neg_of_add_eq_zero_left h,neg_one_mul] using he

end
end ZilberPink.Legendre

/-! ## Algebraicity in de Rham coordinates -/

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
