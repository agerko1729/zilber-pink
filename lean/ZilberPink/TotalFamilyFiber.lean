import ZilberPink.TotalFamilyField
import ZilberPink.TotalFamilySteps
import ZilberPink.TotalFamilyMixed
import ZilberPink.BoundaryFamilyTest

/-! Fiber transversality implies the infinitesimal Higgs equation
for the parameter displacement. -/

namespace ZilberPink.Fuchsian.TotalFamily

open Filter Set Coordinates Matrix Infinitesimal BoundaryFamily PathCover
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {r : ℕ}
  {H : BoundaryFamily.Data E r} {s : E} {F U W : E × ℂ → Mat r} {z : ℂ} {Γ : Subgroup (RationalChange r)}

variable {a : Fin r → ℤ} {P : Finset ℂ} {V : Variation (AffineLine.model P) r}
    {x : punctured P} {R : Realization V (H.coeff s)}

structure Fiberwise (H : BoundaryFamily.Data E r) (F : E × ℂ → Mat r) (a : Fin r → ℤ)
    (Γ : Subgroup (RationalChange r)) (s : E) : Prop where
  regular : H.Regular s
  returns : Returns (H.D s) (H.coeff s) H.x (H.L s) Γ
  analytic : ∀ z ∈ H.D s, AnalyticAt ℂ F (s,z)
  det : ∀ z ∈ H.D s, (F (s,z)).det ≠ 0
  fiber : ∀ z U, Branch H U (s,z) → velocity (flat U F) (0,1) (s,z) ∈ endFiltration a (flat U F (s,z)) (-1)

theorem of_center (h : Center H s F x R) (hr : H.Regular s)
    (ht : Returns (H.D s) (H.coeff s) H.x (H.L s) Γ)
    (hf : ∀ z ∈ H.D s, AnalyticAt ℂ F (s,z)) (hd : ∀ z ∈ H.D s, (F (s,z)).det ≠ 0) :
    Fiberwise H F V.label Γ s := by
  refine ⟨hr,ht,hf,hd,fun z U hu => ?_⟩
  have hz := hu.2.self_of_nhds.2.1
  have ha := hf z hz
  have hb := hu.det hr
  have he := hu.solves hr ht h.domain
  let B := flat U F
  have hg := (deriv_space (analytic_flat hu hr ha)).unique ((inverse_derivative he hb).fun_mul (deriv_space ha).differentiableAt.hasDerivAt)
  have hh : fderiv ℂ B (s,z) (0,1) = (U (s,z))⁻¹ * (deriv (fun t => F (s,t)) z - H.coeff s z * F (s,z)) := by
    rw [show fderiv ℂ B (s,z) (0,1) = _ from hg]
    simp only [mul_assoc,neg_mul,mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hb),mul_sub]
    abel
  have hB : (B (s,z)).det ≠ 0 := det_flat hb (hd z hz)
  apply (velocity_mem_iff hB _ _).mpr
  intro i j hij
  rw [hh,show B (s,z) = _ from flat.eq_1 U F _,Matrix.mul_inv_rev,
    nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hb),mul_assoc,
    mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hb)]
  exact h.flags.drop (show z ∈ punctured P from h.domain ▸ hz) (ha.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl) (hd z hz) (by omega)

theorem fiber_covariant (h : Center H s F x R) (hf : ∀ᶠ y in 𝓝 s, Fiberwise H F V.label Γ y)
    (hu : Branch H U (s,z)) (v : E) :
    Realization.covariant (H.coeff s) (drift H F s v) z ∈ endFiltration V.label (F (s,z)) (-1) := by
  have hk := hf.self_of_nhds
  have hr := hk.regular
  have hz := hu.2.self_of_nhds.2.1
  have ha := hk.analytic z hz
  have hd := hk.det z hz
  have ht : ReturnLevel H Γ s := hf.mono fun _ h => h.returns
  let G := drift H F s v
  let B := flat U F
  have hB : AnalyticAt ℂ B (s,z) := analytic_flat hu hr ha
  have hD : (B (s,z)).det ≠ 0 := det_flat (hu.det hr) hd
  have hm : ∀ᶠ p in 𝓝 (s,z), velocity B (0,1) p ∈ endFiltration V.label (B p) (-1) := by
    filter_upwards [hu.near,(continuous_fst.tendsto (s,z)).eventually hf] with t ht hh
    exact hh.fiber _ _ ht
  have hs := derivative_transverse hB hD (v,0) (0,1) (-1) hm
  have hg := (hu.analytic_drift hr ht ha hd v).differentiableAt.hasDerivAt
  have hU := hu.solves hr hk.returns h.domain
  have hi := isUnit_iff_ne_zero.mpr (hu.det hr)
  have he : (fun t => velocity B (v,0) (s,t)) =ᶠ[𝓝 z] fun t => (U (s,t))⁻¹ * G t * U (s,t) := by
    have hc : ContinuousAt (fun t => (s,t)) z := continuousAt_const.prodMk continuousAt_id
    filter_upwards [hc.eventually hu.near] with t ht'
    have h' := ht'.2.self_of_nhds.2.1
    exact ht'.displaced hr ht (hk.analytic _ h') (hk.det _ h') v
  have hsol := (((inverse_derivative hU (hu.det hr)).fun_mul hg).fun_mul hU).congr_of_eventuallyEq he
  have hi' := (deriv_space (analytic_velocity hB hD (v,0))).unique hsol
  have hh := mem_conjugate (hu.det hr) hs
  rw [hi'] at hh
  simp only [B,flat,mul_add,add_mul,mul_assoc,neg_mul,mul_neg,mul_nonsing_inv_cancel_left _ _ hi,
    mul_nonsing_inv _ hi,mul_one] at hh
  unfold Realization.covariant
  rw [sub_eq_add_neg,add_comm (deriv _ _)]
  exact hh

end
end ZilberPink.Fuchsian.TotalFamily
