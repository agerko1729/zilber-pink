import ZilberPink.LegendreAutComparison

/-!
# The specific differential conjugate preserves the period line
-/

/-!
## Conjugating a comparison through the two differential frames
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates UpperCharts

open PlaneGraph
namespace Absolute

def slope (x : ℂ) : ℂ := (Patch.pick x).value x

def twist (σ : ℂ ≃+* ℂ) (x y : ℂ) (T : Mat 2) : Mat 2 :=
  PlaneGraph.frame (σ y) (σ y) * σ.toRingHom.mapMatrix (deRhamMap x y T) * (PlaneGraph.frame (σ x) (σ x))⁻¹

variable (σ : ℂ ≃+* ℂ) {x y : ℂ} (hx : x ∉ twice) (hy : y ∉ twice) (T : Mat 2)

theorem off (h : x ∉ twice) : σ x ∉ twice := by
  simp only [twice,Finset.mem_insert,Finset.mem_singleton,not_or] at h ⊢
  exact ⟨(map_ne_zero σ).mpr h.1,fun e => h.2 (σ.injective (e.trans (map_one σ).symm))⟩

include hx hy in
theorem comparison_twist : deRhamMap (σ x) (σ y) (twist σ x y T) = σ.toRingHom.mapMatrix (deRhamMap x y T) := by
  have hu := isUnit_iff_ne_zero.mpr (PlaneGraph.det_frame (off σ hx))
  have hv := isUnit_iff_ne_zero.mpr (PlaneGraph.det_frame (off σ hy))
  simp only [deRhamMap,twist,mul_assoc,Matrix.nonsing_inv_mul _ hu,mul_one,Matrix.nonsing_inv_mul_cancel_left _ _ hv]

include hx hy in
theorem det_twist : (twist σ x y T).det = σ T.det := by
  have he := congrArg Matrix.det (comparison_twist σ hx hy T)
  rw [det_deRhamMap (off σ hx) (off σ hy),← RingHom.map_det,det_deRhamMap hx hy] at he
  change _ = σ (T.det * (y*(1-y)) / (x*(1-x))) at he
  simp only [map_div₀,map_mul,map_sub,map_one] at he
  have hn (u : ℂ) (h : u ∉ twice) : σ u * (1-σ u) ≠ 0 := by
    have ht : σ u ≠ 0 ∧ σ u ≠ 1 := by simpa [twice] using off σ h
    exact mul_ne_zero ht.1 (sub_ne_zero.mpr ht.2.symm)
  exact mul_right_cancel₀ (hn y hy) ((div_left_inj' (hn x hx)).mp he)

include hx in
theorem trace_deRhamMap : (deRhamMap x x T).trace = T.trace := by
  rw [deRhamMap,Matrix.trace_mul_comm,← mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (PlaneGraph.det_frame hx)),one_mul]

include hx in
theorem trace_twist : (twist σ x x T).trace = σ T.trace := by
  rw [← trace_deRhamMap (off σ hx),comparison_twist σ hx hx,RingHom.mapMatrix_apply,← AddMonoidHom.map_trace,trace_deRhamMap hx]
  rfl

include hx in
theorem twist_one : twist σ x x 1 = 1 := by
  rw [twist,deRhamMap,mul_one,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (PlaneGraph.det_frame hx)),
    map_one,mul_one,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (PlaneGraph.det_frame (off σ hx)))]

theorem twist_add (U : Mat 2) : twist σ x y (T+U) = twist σ x y T + twist σ x y U := by
  simp only [twist,deRhamMap,mul_add,add_mul,map_add]

end Absolute
end
end ZilberPink.Legendre

/-! ## Proportionality on the period line -/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates UpperCharts

open PlaneGraph
namespace Absolute

open OrbitDescent.Jet

private theorem same_germ {f g : ℂ → ℂ} (ha : AnalyticAt ℂ f 0) (hb : AnalyticAt ℂ g 0)
    (h : ∀ n, iteratedDeriv n f 0 = iteratedDeriv n g 0) : f =ᶠ[𝓝 0] g := by
  have hh : analyticOrderAt (fun t => f t-g t) 0 = ⊤ := by
    by_contra hn
    obtain ⟨n,hn⟩ := ENat.exists_nat_gt hn
    apply hn.not_ge
    refine (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (ha.sub hb)).mpr fun k _ => ?_
    change iteratedDeriv k (fun t => f t-g t) 0 = 0
    rw [iteratedDeriv_fun_sub ha.contDiffAt hb.contDiffAt,h,sub_self]
  exact (analyticOrderAt_eq_top.mp hh).mono fun _ h => sub_eq_zero.mp h

private theorem rational_branch (σ : ℂ ≃+* ℂ) (C D : MatchCurve) (hr : C.graph.Rational)
    (hx : D.x = σ C.x) (h : ConjugateODE σ C.state D.state) : D.graph.Rational := by
  obtain ⟨G,h₁,_,⟨e,he⟩,hd,_⟩ := C.graph.conjugate_rational hr σ
  have hp : RationalPair σ C.state D.state C.y D.y := RationalPair.coord (I := MatchCurve.Index) (.inl 1)
  have hy := same_germ D.analytic G.analytic (fun n => (hp.iterated h n).symm.trans (hd n).symm)
  have hu : G.x = D.x := h₁.trans hx.symm
  refine ⟨e,?_⟩
  change ∀ᶠ t in 𝓝 0, Matches e.l ((Patch.pick D.x).value (D.x+t)) ((Patch.pick (D.y 0)).value (D.y t))
  filter_upwards [he,hy] with t ht hy'
  rwa [← hu,hy.self_of_nhds,hy']

private theorem proportional (D : MatchCurve) (hr : D.graph.Rational) :
    ∃ e : RationalChange 2, ∃ c : ℂ, D.betti = c • e.l := by
  obtain ⟨e,he⟩ := hr
  let v := (Patch.pick D.x).value
  have hv : AnalyticAt ℂ v D.x := (Patch.pick _).analytic_value (mem_pick D.hx)
  let f := fun t : ℂ => v (D.x+t)
  have hf : AnalyticAt ℂ f 0 := hv.comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero _)
  have hn : ¬ ∀ᶠ t in 𝓝 0, f t = f 0 := by
    intro hn
    have hh : v =ᶠ[𝓝 D.x] fun _ => f 0 := (translate D.x).mpr hn
    exact (Patch.pick _).deriv_value_ne (mem_pick D.hx) (hh.deriv_eq.trans (deriv_const _ _))
  exact ⟨e,Matches.proportional hf.continuousAt hn e.det_left_ne_zero he D.betti_matches⟩

theorem projective (σ : ℂ ≃+* ℂ) {x y : ℂ} (hx : x ∉ twice) (hy : y ∉ twice)
    (T : RationalChange 2) (h : Matches T.l (slope x) (slope y)) :
    Matches (twist σ x y T.l) (slope (σ x)) (slope (σ y)) ∧
      ∃ e : RationalChange 2, ∃ c : ℂ, twist σ x y T.l = c • e.l := by
  have hm := (wedge_iff (f := fun _ => x) (g := fun _ => y) analyticAt_const analyticAt_const hx hy T.l).mpr
    (.of_forall fun _ => h)
  obtain ⟨Y,ha,h₀,he⟩ := implicit_matching hx hy T.l 1 T.det_left_ne_zero (by simp) hm.self_of_nhds
  let C : MatchCurve := ⟨x,Y,hx,h₀.symm ▸ hy,ha,T.l,1,T.det_left_ne_zero,by simp,he⟩
  have hT : C.betti = T.l := by simp [MatchCurve.betti,C]
  have hr : C.graph.Rational := ⟨T,hT ▸ C.betti_matches⟩
  obtain ⟨D,h₁,h₂,H⟩ := MatchCurve.conjugate_state σ C
  have hh := rational_branch σ C D hr h₁ H
  change D.x = σ x at h₁
  change D.y 0 = σ (Y 0) at h₂
  rw [h₀] at h₂
  have hd : σ.toRingHom.mapMatrix (deRhamMap x y T.l) = deRhamMap (σ x) (σ y) D.betti := by
    simpa only [h₁,h₂,hT,show C.x = x from rfl,show C.y 0 = y from h₀] using C.conjugate_map H
  have ht : twist σ x y T.l = D.betti := by
    rw [twist,hd,deRhamMap]
    have hu := isUnit_iff_ne_zero.mpr (PlaneGraph.det_frame (off σ hx))
    have hv := isUnit_iff_ne_zero.mpr (PlaneGraph.det_frame (off σ hy))
    simp only [mul_assoc,Matrix.mul_nonsing_inv _ hu,mul_one,Matrix.mul_nonsing_inv_cancel_left _ _ hv]
  rw [ht]
  exact ⟨by simpa only [slope,h₁,h₂,add_zero] using D.betti_matches.self_of_nhds,proportional D hh⟩

end Absolute
end
end ZilberPink.Legendre
