import ZilberPink.DirichletIterationDistortion

/-!
# Continuity of the transported energy for each integrable metric
-/

namespace ZilberPink.Energy.Dirichlet.Deformation

open Function Filter Set Matrix Cut Hermitian MeasureTheory Dilatation
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {U : Set ℂ} (B : Deformation U) {s : ℂ} (hs : s ∈ U) (z : ℂ)

include hs in
theorem vector_cont (v : ℂ) : ContinuousAt (fun t => fderiv ℝ (B.e t) z v) s := by
  let g := fun p : Point => B.e p.1 p.2
  have h := B.joint s hs z
  have he : (fun t => fderiv ℝ (B.e t) z v) =ᶠ[𝓝 s] fun t => D (0,v) g (t,z) := by
    have ht : ContinuousAt (fun t : ℂ => (t,z)) s := continuousAt_id.prodMk continuousAt_const
    filter_upwards [ht.tendsto.eventually h.near] with t ht'
    have hd := ht'.diff.hasFDerivAt.comp z ((hasFDerivAt_const t z).prodMk (hasFDerivAt_id z))
    exact DFunLike.congr_fun hd.fderiv v
  exact ((h.D (0,v)).par.at.continuousAt).congr_of_eventuallyEq he

private theorem wedge_cont {f g : ℂ → ℂ} (hf : ContinuousAt f s) (hg : ContinuousAt g s) :
    ContinuousAt (fun t => wedge (f t) (g t)) s := by unfold wedge; fun_prop

include hs in
theorem jacobian_cont : ContinuousAt (fun t => (fderiv ℝ (B.e t) z).det) s := by
  simp_rw [Dilatation.det_eq]
  exact wedge_cont (B.vector_cont hs z 1) (B.vector_cont hs z Complex.I)

include hs in
theorem inverse_cont (v : ℂ) : ContinuousAt (fun t => fderiv ℝ (B.e t).symm (B.e t z) v) s := by
  let L := fun t => fderiv ℝ (B.e t) z
  let a := fun t => wedge v (L t Complex.I) / (L t).det
  let b := fun t => wedge (L t 1) v / (L t).det
  have ha : ContinuousAt a s := (wedge_cont continuousAt_const (B.vector_cont hs z Complex.I)).div
    (B.jacobian_cont hs z) (B.det_pos s z).ne'
  have hb : ContinuousAt b s := (wedge_cont (B.vector_cont hs z 1) continuousAt_const).div
    (B.jacobian_cont hs z) (B.det_pos s z).ne'
  have he (t : ℂ) : fderiv ℝ (B.e t).symm (B.e t z) v = (a t:ℂ) + (b t:ℂ)*Complex.I := by
    let N := fderiv ℝ (B.e t).symm (B.e t z)
    have h := fderiv_comp (B.e t z) ((B.smooth t).differentiable (by simp) _)
      ((B.inv t).differentiable (by simp) _)
    rw [show B.e t ∘ (B.e t).symm = id from funext (B.e t).apply_symm_apply,fderiv_id,(B.e t).symm_apply_apply] at h
    have hh : L t (N v) = v := DFunLike.congr_fun h.symm v
    have hd : (L t).det ≠ 0 := (B.det_pos t z).ne'
    have hx : a t = (N v).re := by
      unfold a
      conv_lhs => rw [← hh,wedge_map,mul_div_cancel_left₀ _ hd]
      simp [wedge]
    have hy : b t = (N v).im := by
      unfold b
      conv_lhs => rw [← hh,wedge_map,mul_div_cancel_left₀ _ hd]
      simp [wedge]
    rw [hx,hy,Complex.re_add_im]
  simp_rw [he]
  fun_prop

variable {F Ω : Type} [Group F] [TopologicalSpace Ω] {r : ℕ}
    {X : FlatCover F Ω} {ρ : F →* Mat r} (A : FlatMetric X ρ)

include hs in
theorem load_cont (hz : z ∈ X.base) : ContinuousAt (fun t => B.load A t z) s := by
  obtain ⟨p,hp⟩ := X.onto ⟨z,hz⟩
  have hx : X.z p = z := congrArg Subtype.val hp
  let H := A.localForm p
  let q := fun (v t : ℂ) => cartanSq (H z) (fderiv ℝ H z (fderiv ℝ (B.e t).symm (B.e t z) v))
  have hq (v : ℂ) : ContinuousAt (q v) s := by
    have hc : Continuous (fun M : Mat r => cartanSq (H z) M) := by unfold cartanSq; fun_prop
    exact hc.continuousAt.comp ((fderiv ℝ H z).continuous.continuousAt.comp (B.inverse_cont hs z v))
  have he (t : ℂ) : (B.reference A t).baseDensity (B.e t z) = q 1 t + q Complex.I t := by
    have hh := (B.reference A t).baseDensity_eq p
    change (B.reference A t).baseDensity (B.e t (X.z p)) = Hermitian.density (H ∘ (B.e t).symm) (B.e t (X.z p)) at hh
    rw [hx] at hh
    have hH : DifferentiableAt ℝ H ((B.e t).symm (B.e t z)) := by
      rw [(B.e t).symm_apply_apply,← hx]
      exact (local_smooth A p).differentiableAt one_ne_zero
    have hv (v : ℂ) : cartanSq ((H ∘ (B.e t).symm) (B.e t z)) (fderiv ℝ (H ∘ (B.e t).symm) (B.e t z) v) = q v t := by
      have hE := hH.hasFDerivAt.comp (B.e t z) ((B.inv t).differentiable (by simp) _).hasFDerivAt
      have hve : fderiv ℝ (H ∘ (B.e t).symm) (B.e t z) v =
          fderiv ℝ H ((B.e t).symm (B.e t z)) (fderiv ℝ (B.e t).symm (B.e t z) v) :=
        congrArg (fun M : ℂ →L[ℝ] Mat r => M v) hE.fderiv
      rw [hve,Function.comp_apply,Homeomorph.symm_apply_apply]
    exact hh.trans (congrArg₂ (· + ·) (hv 1) (hv Complex.I))
  simp only [load,he]
  exact (B.jacobian_cont hs z).abs.mul ((hq 1).add (hq Complex.I))

def movedTotal (t : ℂ) := (B.reference A t).total (B.covers X t).base

include hs in
theorem movedTotal_cont (hi : IntegrableOn A.baseDensity X.base) : ContinuousAt (B.movedTotal A) s := by
  have hm := X.open_base.measurableSet
  have hh (t : ℂ) : IntegrableOn (B.load A t) X.base :=
    (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hm
      (fun z _ => ((B.smooth t).differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt)
      (B.e t).injective.injOn _).mp (B.integrable hi t)
  have he : B.movedTotal A = fun t => ∫ z in X.base, B.load A t z := funext fun t => B.total_load A t hm
  rw [he]
  refine tendsto_integral_filter_of_dominated_convergence (fun z => 2*A.baseDensity z)
    (.of_forall fun t => (hh t).aestronglyMeasurable) ?_ (hi.const_mul _) ?_
  · refine .of_forall fun t => (ae_restrict_mem hm).mono fun z hz => ?_
    rw [Real.norm_of_nonneg (B.load_nonneg A t z)]
    exact B.load_le A t hz
  exact (ae_restrict_mem hm).mono fun z hz => B.load_cont hs z A hz

end
end ZilberPink.Energy.Dirichlet.Deformation
