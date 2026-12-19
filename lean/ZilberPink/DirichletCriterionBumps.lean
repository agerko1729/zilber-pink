import ZilberPink.DirichletCriterionPlane

/-!
# Smooth holomorphic motion of finitely many punctures
-/

namespace ZilberPink.Energy.Dirichlet

open Filter Set Cut Hermitian Function
open scoped Topology ContDiff
noncomputable section

private theorem smooth_inverse (e : ℂ ≃ₜ ℂ) (h : ContDiff ℝ ∞ (e : ℂ → ℂ))
    (hi : ContDiff ℝ 1 (e.symm : ℂ → ℂ)) : ContDiff ℝ ∞ (e.symm : ℂ → ℂ) := by
  have hA (z : ℂ) : ∃ A : ℂ ≃L[ℝ] ℂ, HasFDerivAt e (A : ℂ →L[ℝ] ℂ) z := by
    have hd := h.differentiable (by simp) z
    let L := fderiv ℝ e z
    have he : (fderiv ℝ e.symm (e z)).comp L = ContinuousLinearMap.id ℝ ℂ := by
      rw [show L = fderiv ℝ e z from rfl,← fderiv_comp z (hi.differentiable one_ne_zero _) hd,
        show e.symm ∘ e = id from funext e.symm_apply_apply,fderiv_id]
    have hl : Injective L := by
      intro x y hxy
      have hh : ((fderiv ℝ e.symm (e z)).comp L) x = ((fderiv ℝ e.symm (e z)).comp L) y :=
        congrArg (fderiv ℝ e.symm (e z)) hxy
      rwa [he] at hh
    have hk : L.ker = ⊥ := LinearMap.ker_eq_bot.mpr hl
    have hr : L.range = ⊤ := LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hl)
    refine ⟨ContinuousLinearEquiv.ofBijective L hk hr,?_⟩
    rw [ContinuousLinearEquiv.coe_ofBijective]
    exact hd.hasFDerivAt
  choose A hA using hA
  exact e.contDiff_symm hA h

variable {I : Type*} [Fintype I] {q : I → ℂ} (B : MotionBumps q)

theorem bumps_smooth : ContDiff ℝ ∞ (uncurry B.motion) := by
  refine contDiff_snd.add (ContDiff.sum fun i _ => ?_)
  exact ((B.bump i).contDiff.comp contDiff_snd).smul
    (((contDiff_apply ℝ ℂ i).comp contDiff_fst).sub contDiff_const)

theorem exists_deformation {f : ℂ → I → ℂ} {a : ℂ} (hf : AnalyticAt ℂ f a) (h₀ : f a = q) :
    ∃ U : Set ℂ, IsOpen U ∧ a ∈ U ∧ ∃ M : Deformation U, ∀ t ∈ U, (M.e t : ℂ → ℂ) = B.motion (f t) := by
  classical
  obtain ⟨V,hV,_,hb,_⟩ := uniform_motion_differential B.compact_disks (fun _ _ => B.smooth.contDiffAt)
    (Eventually.of_forall fun t _ hz => B.outside t hz) B.at_center
  obtain ⟨e,he⟩ := B.exists_smooth_motions
  have hq : Tendsto f (𝓝 a) (𝓝 q) := h₀ ▸ hf.continuousAt.tendsto
  obtain ⟨U,hU,ho,ha⟩ := mem_nhds_iff.mp ((hq.eventually he).and ((hq.eventually hV).and hf.eventually_analyticAt))
  let g t := if t ∈ U then e (f t) else Homeomorph.refl ℂ
  have hge (t : ℂ) (ht : t ∈ U) : (g t : ℂ → ℂ) = B.motion (f t) := by rw [show g t = e (f t) from if_pos ht,(hU ht).1.1]
  have hgs (t : ℂ) : ContDiff ℝ ∞ (g t : ℂ → ℂ) := by
    by_cases ht : t ∈ U
    · rw [hge t ht]
      exact (bumps_smooth B).comp (contDiff_const.prodMk contDiff_id)
    rw [show g t = Homeomorph.refl ℂ from if_neg ht]
    exact contDiff_id
  refine ⟨U,ho,ha,⟨g,hgs,?_,?_,?_,?_⟩,hge⟩
  · intro t
    apply smooth_inverse _ (hgs t)
    by_cases ht : t ∈ U
    · rw [show g t = e (f t) from if_pos ht]
      exact (hU ht).1.2
    rw [show g t = Homeomorph.refl ℂ from if_neg ht]
    exact contDiff_id
  · intro t x
    by_cases ht : t ∈ U
    · rw [hge t ht]
      exact hb _ (hU ht).2.1 x
    rw [show g t = Homeomorph.refl ℂ from if_neg ht]
    change ‖fderiv ℝ id x - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1/16
    simp
  · intro t ht z
    have heq : (fun p : Point => g p.1 p.2) =ᶠ[𝓝 (t,z)] (fun p => B.motion (f p.1) p.2) := by
      filter_upwards [continuous_fst.continuousAt.eventually (ho.eventually_mem ht)] with p hp
      exact congrFun (hge p.1 hp) p.2
    filter_upwards [continuous_fst.continuousAt.eventually (ho.eventually_mem ht),eventually_eventually_nhds.mpr heq]
      with p hp hp'
    refine ContDiffAt.congr_of_eventuallyEq ?_ hp'
    have he : ContDiffAt ℝ ∞ f p.1 := (hU hp).2.2.contDiffAt.restrict_scalars ℝ
    exact (bumps_smooth B).contDiffAt.comp p ((he.comp p contDiffAt_fst).prodMk contDiffAt_snd)
  · intro t ht z
    have h := (B.analytic_parameter z (f t)).differentiableAt.comp t (hU ht).2.2.differentiableAt
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [ho.eventually_mem ht] with s hs
    exact congrFun (hge s hs) z

end
end ZilberPink.Energy.Dirichlet
