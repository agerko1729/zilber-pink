import ZilberPink.TotalFamilyFiber

/-! Following a moving end changes the displacement by a
multiple of the fiber derivative. -/

namespace ZilberPink.Fuchsian.TotalFamily

open Filter Set Coordinates Matrix Infinitesimal BoundaryFamily PathCover
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {r : ℕ}
  {H : BoundaryFamily.Data E r} {s : E} {F U W : E × ℂ → Mat r} {z : ℂ} {Γ : Subgroup (RationalChange r)}

variable {a : Fin r → ℤ} {g : E → ℂ} {T : E → Mat r}

theorem Branch.moving_ratio (hu : Branch H U (s,g s)) (hr : H.Regular s) (hk : ReturnLevel H Γ s)
    (hg : AnalyticAt ℂ g s) (hT : AnalyticAt ℂ T s) (hc : T s = 1)
    (hl : ∀ᶠ y in 𝓝 s, ∃ M, H.reaches s (g s) M ∧ H.reaches y (g y) (T y * M)) :
    ∀ᶠ y in 𝓝 s, U (y,g y) = T y * U (s,g s) := by
  let f := fun y => (y,g y)
  have hf : AnalyticAt ℂ f s := analyticAt_id.prod hg
  let K := fun y => T y * U (s,g s)
  have ha : AnalyticAt ℂ K s := hT.fun_mul analyticAt_const
  have he : K s = U (s,g s) := by simp [K,hc]
  have hd : (K s).det ≠ 0 := he.symm ▸ hu.det hr
  have hp : ∀ᶠ y in 𝓝 s, ∃ e : RationalChange r, U (y,g y) = K y * e.l := by
    filter_upwards [hf.continuousAt.eventually hu.2,hl,hr.fibers,hk] with y hU hL ha hy
    obtain ⟨M,h₁,h₂⟩ := hL
    obtain ⟨e,_,he⟩ := hk.self_of_nhds.change hr.fibers.self_of_nhds.1 hu.2.self_of_nhds h₁
    obtain ⟨e',_,he'⟩ := hy.change ha.1 h₂ hU
    refine ⟨e*e',?_⟩
    change U (y,g y) = _ at he'
    rw [he',he,RationalChange.mul_l]
    simp only [K,mul_assoc]
  have hh := constant_ratio (B := fun y => U (y,g y)) ha (hu.1.comp_of_eq hf rfl) hd hp
  rw [he,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hu.det hr))] at hh
  simpa only [mul_one] using hh

theorem velocity_moving {Y : E × ℂ → Mat r} (h : AnalyticAt ℂ Y (s,g s)) (hg : AnalyticAt ℂ g s) (v : E) :
    velocity (fun t => Y (t,g t)) v s =
    velocity Y (v,0) (s,g s) + fderiv ℂ g s v • velocity Y (0,1) (s,g s) := by
  let f := fun y => (y,g y)
  have hf := (hasFDerivAt_id s).prodMk hg.differentiableAt.hasFDerivAt
  have hd : fderiv ℂ f s v = (v,0) + fderiv ℂ g s v • (0,1) := by
    have he : fderiv ℂ f s v = (v,fderiv ℂ g s v) := DFunLike.congr_fun hf.fderiv v
    rw [he]
    simp
  have hh := velocity_comp (g:=f) h.differentiableAt hf.differentiableAt v
  rw [hd,velocity_add,velocity_smul] at hh
  exact hh

theorem moving_displacement (h : Fiberwise H F a Γ s) (hr : ReturnLevel H Γ s)
    (hu : Branch H U (s,g s)) (hg : AnalyticAt ℂ g s)
    {K : Mat r} (hk : K.det ≠ 0) {B : E → Mat r} (hB : AnalyticAt ℂ B s) (hb : (B s).det ≠ 0)
    (hs : ∀ᶠ y in 𝓝 s, ∀ p, step a (K * U (s,g s) * flat U F (y,g y)) p = step a (B y) p) (v : E) :
    drift H F s v (g s) - K⁻¹ * velocity B v s * K ∈ endFiltration a (F (s,g s)) (-1) := by
  have hz := hu.2.self_of_nhds.2.1
  have hU := hu.det h.regular
  have hF := h.det _ hz
  let L := U (s,g s)
  let Z := flat U F
  let D := fun t => K * L * Z (t,g t)
  have hL : IsUnit L.det := isUnit_iff_ne_zero.mpr hU
  have hK := isUnit_iff_ne_zero.mpr hk
  have hZ := analytic_flat hu h.regular (h.analytic _ hz)
  have hY : AnalyticAt ℂ (fun t => Z (t,g t)) s := hZ.comp_of_eq (analyticAt_id.prod hg) rfl
  have hD : AnalyticAt ℂ D s := analyticAt_const.fun_mul hY
  have he : L * Z (s,g s) = F (s,g s) := mul_nonsing_inv_cancel_left _ _ hL
  have hd : D s = K * F (s,g s) := by unfold D;rw [mul_assoc,he]
  have hd' : (D s).det ≠ 0 := by rw [hd,det_mul];exact mul_ne_zero hk hF
  have hh := velocity_sub hB hD hb hd' v (hs.mono fun _ hy p => (hy p).symm)
  rw [←endFiltration_eq hs.self_of_nhds] at hh
  have hh' := mem_conjugate (isUnit_nonsing_inv_det _ hK).ne_zero hh
  change K⁻¹ * (velocity D v s - velocity B v s) * K⁻¹⁻¹ ∈ endFiltration a (K⁻¹ * D s) (-1) at hh'
  rw [hd,nonsing_inv_mul_cancel_left _ _ hK,nonsing_inv_nonsing_inv _ hK] at hh'
  let c := fderiv ℂ g s v
  have hm := mem_conjugate hU (h.fiber _ _ hu)
  change L * velocity Z (0,1) (s,g s) * L⁻¹ ∈ endFiltration a (L * Z (s,g s)) (-1) at hm
  rw [he] at hm
  have ht := mem_sum hF hh' (mem_scale hF hm (-c))
  have hv : velocity D v s = K * L * (L⁻¹ * drift H F s v (g s) * L + c • velocity Z (0,1) (s,g s)) * (K*L)⁻¹ := by
    unfold D
    rw [velocity_const_mul hY,velocity_moving hZ hg,hu.displaced h.regular hr (h.analytic _ hz) hF]
  rw [hv] at ht
  simp only [Matrix.mul_inv_rev,mul_add,add_mul,mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,mul_assoc,
    nonsing_inv_mul_cancel_left _ _ hK,nonsing_inv_mul _ hK,mul_nonsing_inv_cancel_left _ _ hL,
    mul_one,neg_smul] at ht
  rw [mul_assoc]
  convert ht using 1
  abel

end
end ZilberPink.Fuchsian.TotalFamily
