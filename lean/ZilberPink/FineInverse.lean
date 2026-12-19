import ZilberPink.AAVContinue

/-!
# A quantitative inverse for an analytic map
-/

namespace ZilberPink.Precision.Locus

open Metric Filter Set
open scoped Topology NNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

omit [FiniteDimensional ℂ E] in
private theorem injective_of_half (D : E →L[ℂ] E) (h : ‖D - ContinuousLinearMap.id ℂ E‖ ≤ 1/2) :
    Function.Injective D := by
  intro u v he
  have hh := ((D - ContinuousLinearMap.id ℂ E).le_opNorm (u-v)).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.id_apply,map_sub,he,sub_self,
    zero_sub,norm_neg] at hh
  exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (u-v)]))

/-- Solve a near-identity system analytically on an explicit ball. -/
theorem exists_analytic_inverse_on_ball {F : E → E} {x : E} {R : ℝ} (hr : 0 < R)
    (ha : ∀ w, AnalyticAt ℂ F w)
    (hb : ∀ w ∈ ball x (32*R), ‖fderiv ℂ F w - ContinuousLinearMap.id ℂ E‖ ≤ 1/2) :
    ∃ g : E → E, g (F x) = x ∧ AnalyticOnNhd ℂ g (ball (F x) (8*R)) ∧
      (∀ t ∈ ball (F x) (8*R), F (g t) = t ∧ g t ∈ ball x (32*R)) ∧
      (∀ w ∈ ball x (32*R), g (F w) = w) ∧
      ∀ t ∈ ball (F x) (8*R), ∀ w ∈ ball (F x) (8*R), dist (g t) (g w) ≤ 2 * dist t w := by
  cases subsingleton_or_nontrivial E
  · refine ⟨fun _ => x,rfl,fun _ _ => analyticAt_const,fun t _ => ⟨Subsingleton.elim _ _,mem_ball_self (by positivity)⟩,
      fun w _ => Subsingleton.elim _ _,fun _ _ _ _ => ?_⟩
    rw [dist_self]
    positivity
  letI := FiniteDimensional.complete ℂ E
  let D := ball x (32*R)
  let I := ContinuousLinearEquiv.refl ℂ E
  have hi : ‖I.symm.toContinuousLinearMap‖₊ = 1 := ContinuousLinearMap.nnnorm_id
  have hc : Subsingleton E ∨ (1/2 : ℝ≥0) < ‖I.symm.toContinuousLinearMap‖₊⁻¹ := by
    right
    rw [hi]
    norm_num
  have hf : ApproximatesLinearOn F I.toContinuousLinearMap D (1/2) := by
    intro a ha' b hb'
    exact Convex.norm_image_sub_le_of_norm_fderiv_le' (fun w _ => (ha w).differentiableAt)
      hb (convex_ball _ _) hb' ha'
  let H := hf.toOpenPartialHomeomorph F D hc isOpen_ball
  have htar : closedBall (F x) (8*R) ⊆ H.target := by
    have he := hf.closedBall_subset_target hc isOpen_ball (by positivity : 0 ≤ 16*R)
      (closedBall_subset_ball (by linarith : 16*R < 32*R))
    rw [hi] at he
    convert he using 2
    norm_num
    ring
  have hH (w) (hw : w ∈ H.target) : AnalyticAt ℂ H.symm w := by
    have ht : H.symm w ∈ D := H.map_target hw
    have hinj := injective_of_half _ (hb _ ht)
    let e := (LinearEquiv.ofBijective (fderiv ℂ F (H.symm w)).toLinearMap
      ⟨hinj,LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv
    exact H.analyticAt_symm (i := e) hw (ha _) rfl
  have h₀ : x ∈ D := mem_ball_self (by positivity)
  have ht : ball (F x) (8*R) ⊆ H.target := ball_subset_closedBall.trans htar
  refine ⟨H.symm,H.left_inv h₀,fun t h => hH t (ht h),fun t h => ⟨H.right_inv (ht h),H.map_target (ht h)⟩,
    fun w h => H.left_inv h,fun t hv w hw => ?_⟩
  have he := hf _ (H.map_target (ht hv)) _ (H.map_target (ht hw))
  change ‖F (H.symm t) - F (H.symm w) - (H.symm t-H.symm w)‖ ≤ 1/2*‖H.symm t-H.symm w‖ at he
  have he' : F (H.symm t) = t := H.right_inv (ht hv)
  have he'' : F (H.symm w) = w := H.right_inv (ht hw)
  rw [he',he'',norm_sub_rev] at he
  have h := norm_sub_norm_le (H.symm t-H.symm w) (t-w)
  rw [dist_eq_norm,dist_eq_norm]
  linarith

end ZilberPink.Precision.Locus
