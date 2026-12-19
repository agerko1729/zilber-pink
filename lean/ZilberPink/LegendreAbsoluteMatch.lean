import ZilberPink.LegendreAbsoluteMap

/-!
# The specific differential conjugate preserves the period line
-/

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
