import ZilberPink.ACXRealization

/-!
# Horizontal isomorphisms in Betti coordinates

The overlap law for the local comparison matrices propagates
the differential equation at a chart center to a neighborhood.
In that chart a horizontal endomorphism is constant.
-/

namespace ZilberPink.Fuchsian

open Filter Coordinates AffineLine Metric
open scoped Topology Matrix.Norms.Frobenius

variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r} {A F : ℂ → Mat r}

private theorem of_near {x : Space P} {Q : ℂ → Prop} (h : (model P).Near x (fun y => Q (coord y))) :
    ∀ᶠ z in 𝓝 (coord x), Q z := by
  obtain ⟨U,hU,hh⟩ := h.in_chart (j := 0) (by simp)
  rw [chart_zero] at hU
  have hc : Continuous (fun z : ℂ => ![(1:ℂ),z]) := continuous_pi (by intro i; fin_cases i <;> fun_prop)
  filter_upwards [hc.continuousAt.eventually hU,P.finite_toSet.isClosed.isOpen_compl.mem_nhds (coord_notMem x)] with z hz hn
  exact hh (of z hn) (by simp) (by simpa using hz)

private theorem near_of_coord {x : Space P} {Q : ℂ → Prop} (h : ∀ᶠ z in 𝓝 (coord x), Q z) :
    (model P).Near x (fun y => Q (coord y)) := by
  refine ⟨0,by simp,{v | Q (v 1)},?_,fun _ _ ht => by simpa using ht⟩
  rw [chart_zero]
  exact (continuous_apply (1 : Fin 2)).continuousAt.eventually h

namespace Realization

variable (C : Realization V A)

theorem equation_near (x : Space P) :
    ∀ᶠ z in 𝓝 (coord x), (C.C x z).det ≠ 0 ∧ HasDerivAt (C.C x) (A z * C.C x z) z := by
  apply of_near
  apply ((V.openPatch _ _ (V.covers x)).and (C.overlap x).near).mono
  rintro y ⟨hy,ho⟩
  let T := V.transition (V.covers y) hy
  have he : C.C x =ᶠ[𝓝 (coord y)] fun z => C.C y z * T.l := by
    apply of_near
    apply (ho.and ((C.overlap y).and ((V.openPatch _ _ (V.covers y)).and
      ((V.openPatch _ _ hy).and (V.locallyConstant y x y (V.covers y) hy))))).mono
    rintro w ⟨h₁,h₂,hw,hx,ht⟩
    have he' : (V.transition hw hx).l = T.l := congrArg (fun B => B.map (Int.castRingHom ℂ)) ht
    change C.C x (coord w) = C.C y (coord w) * T.l
    rw [← h₁ hx,← h₂ hw,← he',mul_assoc,← RationalChange.mul_l,V.transition_mul]
  have hex : C.C x (coord y) = C.C y (coord y) * T.l := he.self_of_nhds
  constructor
  · rw [hex,Matrix.det_mul]
    exact mul_ne_zero (C.det y) T.det_left_ne_zero
  exact (((C.equation y).mul_const T.l).congr_deriv (by rw [hex,mul_assoc])).congr_of_eventuallyEq he

noncomputable def bettiEnd (F : ℂ → Mat r) (x : Space P) : Mat r :=
  (C.C x (coord x))⁻¹ * F (coord x) * C.C x (coord x)

theorem bettiEnd_flat (h : Horizontal P A A F) (x : Space P) :
    (model P).Near x (fun y => ∀ hy : y ∈ V.patch x,
      C.bettiEnd F x * (V.transition hy (V.covers y)).l = (V.transition hy (V.covers y)).l * C.bettiEnd F y) := by
  let G := fun z => (C.C x z)⁻¹ * F z * C.C x z
  have hd : ∀ᶠ z in 𝓝 (coord x), HasDerivAt G 0 z := by
    filter_upwards [C.equation_near x,P.finite_toSet.isClosed.isOpen_compl.mem_nhds (coord_notMem x)] with z hz hn
    apply (((inverse_derivative hz.2 hz.1).fun_mul (h z hn)).fun_mul hz.2).congr_deriv
    simp only [add_mul,mul_sub,sub_mul,mul_assoc,neg_mul,(C.C x z).mul_nonsing_inv (isUnit_iff_ne_zero.mpr hz.1),mul_one]
    abel
  obtain ⟨a,ha,hu⟩ := Metric.mem_nhds_iff.mp hd
  have hc : ∀ᶠ z in 𝓝 (coord x), G z = G (coord x) := by
    filter_upwards [ball_mem_nhds _ ha] with z hz
    exact isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
      (fun t ht => (hu ht).differentiableAt.differentiableWithinAt) (fun t ht => (hu ht).deriv) hz (mem_ball_self ha)
  apply ((near_of_coord hc).and (C.overlap x)).mono
  rintro y ⟨he,hh⟩ hy
  let T := V.transition (V.covers y) hy
  change G (coord x) * T.v = T.v * C.bettiEnd F y
  rw [← he]
  unfold G bettiEnd
  rw [← hh hy,Matrix.mul_inv_rev,Matrix.inv_eq_right_inv T.lv]
  change T.v * _ * F (coord y) * (_ * T.l) * T.v = _
  simp only [mul_assoc,T.lv,mul_one]

end Realization
end ZilberPink.Fuchsian
