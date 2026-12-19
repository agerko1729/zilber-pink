import ZilberPink.ConstantRank
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Continuing analytic equations on a small implicit sheet

The derivative of the normalized coordinate map stays within
one half of the identity on the larger ball. The analytic equation need only be defined there. The inverse on
a smaller ball lets us continue along straight complex lines.
-/

namespace ZilberPink.Precision.Locus

open Metric Filter Set
open scoped Topology NNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

omit [FiniteDimensional ℂ E] in
private theorem injective_near_id (D : E →L[ℂ] E) (h : ‖D - ContinuousLinearMap.id ℂ E‖ ≤ 1/2) :
    Function.Injective D := by
  intro u v he
  have hh := ((D - ContinuousLinearMap.id ℂ E).le_opNorm (u-v)).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.id_apply,map_sub,he,sub_self,
    zero_sub,norm_neg] at hh
  exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (u-v)]))

theorem near_analytic_fiber_zero {T : Type} [NormedAddCommGroup T] [NormedSpace ℂ T]
    {F : E → E} {x y : E}
    (ha : ∀ w, AnalyticAt ℂ F w)
    (hb : ∀ w ∈ ball x (32 * dist y x), ‖fderiv ℂ F w - ContinuousLinearMap.id ℂ E‖ ≤ 1/2)
    (S : Submodule ℂ E) {q : E → T} (hq : AnalyticOnNhd ℂ q (ball x (32 * dist y x)))
    (hz : ∀ᶠ w in 𝓝 x, F w - F x ∈ S → q w = 0) :
    ∀ᶠ w in 𝓝 y, F w - F x ∈ S → q w = 0 := by
  by_cases hxy : y = x
  · rwa [hxy]
  letI : Nontrivial E := ⟨⟨y,x,hxy⟩⟩
  letI := FiniteDimensional.complete ℂ E
  let R := dist y x
  have hr : 0 < R := dist_pos.mpr hxy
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
    have hinj := injective_near_id _ (hb _ ht)
    let e := (LinearEquiv.ofBijective (fderiv ℂ F (H.symm w)).toLinearMap
      ⟨hinj,LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv
    exact H.analyticAt_symm (i := e) hw (ha _) rfl
  have h₀ : x ∈ D := mem_ball_self (by positivity)
  have hy : y ∈ ball x (2*R) := mem_ball.mpr (by change R < 2*R; linarith)
  filter_upwards [isOpen_ball.mem_nhds hy] with w hw hm
  have hD : w ∈ D := ball_subset_ball (by linarith : 2*R ≤ 32*R) hw
  have hsmall : ‖F w - F x‖ ≤ 4 * R := by
    have he := hf w hD x h₀
    change ‖F w - F x - (w-x)‖ ≤ 1/2*‖w-x‖ at he
    have he' := norm_add_le (F w - F x - (w-x)) (w-x)
    rw [sub_add_cancel] at he'
    have hh := mem_ball.mp hw
    rw [dist_eq_norm] at hh
    linarith
  let p := fun t : ℂ => F x + t • (F w - F x)
  have hp (t) : AnalyticAt ℂ p t := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have ht (t) (ht : t ∈ ball 0 2) : p t ∈ H.target := by
    apply htar
    rw [mem_closedBall,dist_eq_norm]
    simp only [p,add_sub_cancel_left,norm_smul]
    exact (mul_le_mul (mem_ball_zero_iff.mp ht).le hsmall (norm_nonneg _) (by norm_num)).trans (by linarith)
  let g := H.symm ∘ p
  have hga : AnalyticOnNhd ℂ g (ball 0 2) := fun t hm => (hH _ (ht t hm)).comp (hp t)
  have hg₀ : g 0 = x := by simp only [g,p,Function.comp_apply,zero_smul,add_zero]; exact H.left_inv h₀
  have hg₁ : g 1 = w := by
    simp only [g,p,Function.comp_apply,one_smul,add_comm (F x),sub_add_cancel]
    exact H.left_inv hD
  have hzero : q ∘ g =ᶠ[𝓝 0] 0 := by
    have hu : Tendsto g (𝓝 0) (𝓝 x) := hg₀ ▸ (hga 0 (mem_ball_self (by norm_num))).continuousAt.tendsto
    filter_upwards [hu.eventually hz,ball_mem_nhds (0 : ℂ) zero_lt_two] with t hq' htt
    apply hq'
    have hh : F (g t) = p t := H.right_inv (ht t htt)
    rw [hh,show p t - F x = t • (F w - F x) by simp [p]]
    exact S.smul_mem t hm
  have he : AnalyticOnNhd ℂ (q ∘ g) (ball 0 2) := fun t h => (hq (g t) (H.map_target (ht t h))).comp (hga t h)
  have he' := he.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball _ _).isPreconnected
    (mem_ball_self zero_lt_two) hzero (show (1 : ℂ) ∈ ball 0 2 by simp)
  simpa only [Function.comp_apply,hg₁,Pi.zero_apply] using he'

end ZilberPink.Precision.Locus
