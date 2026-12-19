import ZilberPink.LegendreAutGraph
import ZilberPink.PeriodRationalCofinite

/-!
# Dimension and finite fibers of an elliptic period correspondence
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates UpperCharts

open PlaneGraph

theorem Corresponds.deriv_ne {x : ℂ} {y : ℂ → ℂ} (h : Corresponds x y)
    (hx : x ∉ twice) (hy : y 0 ∉ twice) (ha : AnalyticAt ℂ y 0) : deriv y 0 ≠ 0 := by
  obtain ⟨T,hd,he⟩ := h
  have hz : AnalyticAt ℂ (fun t : ℂ => x+t) 0 := analyticAt_const.add analyticAt_id
  have hg := (wedge_iff hz ha (by simpa only [add_zero] using hx) hy T).mpr (by simpa only [add_zero] using he)
  let C : MatchCurve := ⟨x,y,hx,hy,ha,T,1,hd,by simp,hg⟩
  have hu : wedge (C.B 0) (C.A 0) = 0 := by
    have ht : wedge (C.A 0) (C.B 0) = 0 := C.eqn.self_of_nhds
    unfold wedge at ht ⊢
    linear_combination -ht
  change deriv C.y 0 ≠ 0
  rw [C.speed.self_of_nhds]
  exact div_ne_zero (vertical_ne C.det_B C.det_A hu) C.regular

namespace PeriodSquare.Graph

variable (G : Graph)

theorem nonconstant (h : Corresponds G.x G.y) (i : Fin 2) (z : ℂ) :
    ¬ G.hull ⊆ {u | coords u i = z} := by
  intro hh
  have ht : (fun t => G.values t i) =ᶠ[𝓝 0] fun _ => z := by
    filter_upwards [G.lands,G.coord_pt] with t hu hv
    rw [← hv]
    exact hh hu
  have he := ht.deriv_eq
  rw [deriv_const] at he
  fin_cases i
  · change deriv (fun t => G.x+t) 0 = 0 at he
    exact one_ne_zero (((hasDerivAt_id (0:ℂ)).const_add G.x).deriv.symm.trans he)
  · exact h.deriv_ne G.hx G.hy G.analytic he

theorem dimension_special (hr : G.Rational) : sdim G.variety = 1 ∧ G.variety ∈ smallSpecial := by
  letI := M.t1
  have hl : point G.center < G.variety := by
    refine lt_of_le_of_ne (singleton_subset_iff.mpr G.mem_hull) fun he => ?_
    apply G.nonconstant (G.corresponds hr) 0 G.x
    change (G.variety : Set Plane) ⊆ _
    rw [← he]
    exact singleton_subset_iff.mpr rfl
  have h₀ : 0 ≤ sdim (point G.center) := Int.natCast_nonneg _
  have h₁ := sdim_strictMono smooth_plane.1 hl
  obtain ⟨Z,hz,hle⟩ := G.proper hr
  have h₂ := sdim_strictMono smooth_plane.1 (lt_of_le_of_ne (le_whole Z) hz.2)
  rw [dim_plane] at h₂
  have he : G.variety = Z := by
    by_contra hn
    have h₃ := sdim_strictMono smooth_plane.1 (lt_of_le_of_ne (show G.variety ≤ Z from hle) hn)
    omega
  subst Z
  exact ⟨by omega,hz⟩

theorem finite_slice (hr : G.Rational) (i : Fin 2) (z : ℂ) :
    (G.hull ∩ {u | coords u i = z}).Finite := by
  have hc : IsClosed {u | coords u i = z} := by
    have he : zeros (MvPolynomial.X i - MvPolynomial.C z) = {u | coords u i = z} := by
      ext x
      simp [zeros,sub_eq_zero]
    rw [← he]
    exact closed_zeros _
  exact M.finite_proper_curve (G.dimension_special hr).1.le (G.closed_hull.inter hc) inter_subset_left
    (fun h => G.nonconstant (G.corresponds hr) i z (h.trans inter_subset_right))

end PeriodSquare.Graph
end
end ZilberPink.Legendre
