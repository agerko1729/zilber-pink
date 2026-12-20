import ZilberPink.TotalFamilyMoving
import ZilberPink.TotalFamilyOrder
import ZilberPink.BoundaryFamilyNormal
import ZilberPink.BoundaryFamilyGlobal

/-! In a cyclic logarithmic frame the displacement is regular
modulo the first negative filtration step. -/

namespace ZilberPink.Fuchsian.TotalFamily

open Filter Set Coordinates Matrix Infinitesimal BoundaryFamily PathCover
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {r : ℕ}
  {H : BoundaryFamily.Data E r} {s : E} {F U W : E × ℂ → Mat r} {z : ℂ} {Γ : Subgroup (RationalChange r)}

open PlaneVariation HiggsGerm
variable {P : Finset ℂ} {p : Pole P} {V : Variation (AffineLine.model P) r}
  {x : punctured P} {R : Realization V (H.coeff s)} {J : V.EndBasis (line P) p}
  {g : E → ℂ → ℂ} {T : ℂ × E → Mat r}

theorem frobenius {B : E → Mat r} (h : (open scoped Matrix.Norms.Elementwise in AnalyticAt ℂ B s)) :
    AnalyticAt ℂ B s := by
  have he : B = fun t => ∑ i, ∑ j, B t i j • (Matrix.single i j 1 : Mat r) := by
    funext t
    simp only [Matrix.smul_single,smul_eq_mul,mul_one]
    exact Matrix.matrix_eq_sum_single _
  have ht (i j:Fin r) : AnalyticAt ℂ (fun y => B y i j) s := by
    open scoped Matrix.Norms.Elementwise in
      exact analyticAt_pi_iff.mp (analyticAt_pi_iff.mp h i) j
  rw [he]
  exact Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ =>
    (ht i j).smul analyticAt_const

omit [NormedSpace ℂ E] in
theorem end_slices {B : ℂ × E → Prop} (h : ∀ᶠ t in 𝓝 ((0:ℂ),s), t.1 ≠ 0 → B t) :
    ∀ᶠ z in 𝓝[≠] (0:ℂ), ∀ᶠ y in 𝓝 s, B (z,y) := by
  obtain ⟨U,hU,W,hW,h⟩ := mem_nhds_prod_iff.mp h
  filter_upwards [nhdsWithin_le_nhds hU,self_mem_nhdsWithin] with z hz hn
  filter_upwards [hW] with y hy
  exact h (show (z,y) ∈ U ×ˢ W from ⟨hz,hy⟩) hn

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem cyclic_eq (J : V.EndBasis (line P) p) (R : Realization V (H.coeff s)) (t : ℂ) :
    cyclicGauge J R t = (R.C (line P (J.place t)) (J.place t) * J.ramified t)⁻¹ := by
  simp only [cyclicGauge,logGauge,Variation.EndBasis.ramified,Matrix.mul_inv_rev,Variation.EndBasis.B,
    Function.comp_apply,Variation.EndBasis.place,p.param_back,mul_div_cancel_left₀ _ p.scale_ne,
    J.G.inv_diskBasis,axis,mul_assoc]

theorem end_displacement (D : EndTest J R g T F) (h : Center H s F x R)
    (hg : g s = axis p) (hmap : H.EndMap s g) (hT : H.Link s g T) (hf : Fiberwise H F V.label Γ s)
    (hr : ReturnLevel H Γ s) (v : E) :
    TransverseAt (R.bettiEnd (drift H F s v)) J := by
  let B := fun t => D.C t * D.B t
  have hB : AnalyticAt ℂ B (0,s) := (frobenius D.comparison).fun_mul (frobenius D.analytic)
  have hb : (B (0,s)).det ≠ 0 := by
    unfold B
    rw [det_mul]
    exact mul_ne_zero D.intertwines.self_of_nhds.1 D.basis
  let A := fun t => velocity B (0,v) (t,s)
  have ha : AnalyticAt ℂ A 0 := (analytic_velocity hB hb (0,v)).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
  refine ⟨A,elementwise ha,?_⟩
  have hu : ∀ᶠ t in 𝓝[≠] (0:ℂ), AnalyticAt ℂ B (t,s) ∧ (B (t,s)).det ≠ 0 :=
    (show Tendsto (fun t : ℂ => (t,s)) (𝓝[≠] 0) (𝓝 (0,s)) from
      (continuousAt_id.prodMk continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds).eventually
      (hB.eventually_analyticAt.and ((continuous_id.matrix_det.continuousAt.comp hB.continuousAt).eventually_ne hb))
  have ht := power_limit J.G.D.pos
  filter_upwards [hu,ht.eventually hT.center,ht.eventually (end_slices hT.solves),
    ht.eventually (end_slices hmap),end_slices D.steps,self_mem_nhdsWithin] with t hb hc hl hm hs hn
  let q := t^J.G.D.m
  let z := g s q
  have he : z = J.place t := congrFun hg q
  let y := line P z
  have hzd : z ∈ H.D s := hm.self_of_nhds.2
  have hz : z ∈ punctured P := h.domain ▸ hzd
  have hy : AffineLine.coord y = z := coord_line hz
  have hg' : AnalyticAt ℂ (fun a => g a q) s := hm.self_of_nhds.1.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
  have hT' : AnalyticAt ℂ (fun a => T (q,a)) s := hl.self_of_nhds.2.1.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  haveI := h.pathConnected
  obtain ⟨M,hM⟩ := hf.regular.exists_reached hzd
  obtain ⟨U,hU,_,hu⟩ := hf.regular.branch hM
  have hU' : Branch H U (s,z) := ⟨hU,hu⟩
  have hl' := hU'.moving_ratio (g:=fun a => g a q) hf.regular hr hg' hT' hc (hl.mono fun _ h => h.2.2.2)
  let Z := R.C y z
  let W := J.ramified t
  let K := cyclicGauge J R t
  have hK : K = (Z * W)⁻¹ := by rw [show K = cyclicGauge J R t from rfl,cyclic_eq,←he]
  have hZ : IsUnit Z.det := isUnit_iff_ne_zero.mpr (show (R.C y z).det ≠ 0 from hy ▸ R.det y)
  have hW : IsUnit W.det := isUnit_iff_ne_zero.mpr (J.ramified_det hn)
  have hk : K.det ≠ 0 := by rw [hK];exact (isUnit_nonsing_inv_det _ (by rw [det_mul];exact hZ.mul hW)).ne_zero
  have hh : ∀ᶠ a in 𝓝 s, ∀ i, step V.label (K * U (s,z) * flat U F (a,g a q)) i = step V.label (B (t,a)) i := by
    filter_upwards [hs,hl'] with a hs he i
    have he' : U (a,g a q) = T (q,a) * U (s,z) := he
    have hu' : K * U (s,z) * flat U F (a,g a q) = K * (T (q,a))⁻¹ * F (a,g a q) := by
      rw [flat,he',Matrix.mul_inv_rev]
      simp only [mul_assoc,mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr (hU'.det hf.regular))]
    rw [hu']
    exact (hs i).symm
  have hB' : AnalyticAt ℂ (fun a => B (t,a)) s := hb.1.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have hc' := moving_displacement hf hr (g:=fun a => g a q) hU' hg' hk hB' hb.2 hh v
  have hv : velocity (fun a => B (t,a)) v s = A t := by
    have hf := (hasFDerivAt_const (𝕜:=ℂ) t s).prodMk (hasFDerivAt_id s)
    exact congrArg (· * (B (t,s))⁻¹) (DFunLike.congr_fun (hb.1.differentiableAt.hasFDerivAt.comp s hf).fderiv v)
  rw [hv,hK,Matrix.mul_inv_rev] at hc'
  have h' := mem_conjugate (isUnit_nonsing_inv_det _ hZ).ne_zero hc'
  have hF := (h.flags.flat_steps y).self_of_nhds.2
  rw [line_coord,hy] at hF
  change ∀ i, step V.label (Z⁻¹ * F (s,g s q)) i = step V.label (V.H y y) i at hF
  rw [endFiltration_eq hF] at h'
  simp only [Matrix.mul_inv_rev,nonsing_inv_nonsing_inv _ hZ,nonsing_inv_nonsing_inv _ hW,
    mul_sub,sub_mul,mul_assoc,nonsing_inv_mul_cancel_left _ _ hZ,nonsing_inv_mul _ hZ,mul_one] at h'
  rw [←he]
  change R.bettiEnd _ y - W * A t * W⁻¹ ∈ endFiltration V.label (V.H y y) (-1)
  rw [Realization.bettiEnd,hy,mul_assoc,mul_assoc]
  exact h'

end
end ZilberPink.Fuchsian.TotalFamily
