import ZilberPink.ArcParameter
import ZilberPink.LeviBarrier

/-!
# Supporting a holomorphic absolute value by a squared norm

Use a square root off the zero set. At a zero any fixed
multiple of the function gives a local lower support after
squaring. This avoids a smoothness assumption on the norm.
-/

namespace ZilberPink.Sampling

open Filter Coordinates
open scoped Topology

variable {d : ℕ} {f : Vec d → ℂ}

theorem exists_square_support (hf : AnalyticAt ℂ f 0) (v : Vec d) (C : ℝ) :
    ∃ s : Vec d → ℂ, AnalyticAt ℂ s 0 ∧ ‖s 0‖^2 = ‖f 0‖ ∧
      (∀ᶠ t in 𝓝 0, ‖s t‖^2 ≤ ‖f t‖) ∧
      (‖fderiv ℂ s 0 v‖^2 ≤ C → ‖fderiv ℂ f 0 v‖^2 ≤ 4 * ‖f 0‖ * C) := by
  by_cases hz : f 0 = 0
  · by_cases hd : fderiv ℂ f 0 v = 0
    · refine ⟨fun _ => 0,analyticAt_const,by simp [hz],.of_forall fun _ => by simp,fun _ => ?_⟩
      simp [hd,hz]
    let a := ((|C|+1 : ℝ) : ℂ) / fderiv ℂ f 0 v
    let s := fun t => a * f t
    have hs : AnalyticAt ℂ s 0 := analyticAt_const.fun_mul hf
    have he : fderiv ℂ s 0 v = ((|C|+1 : ℝ) : ℂ) := by
      rw [show s = fun t => a * f t from rfl,fderiv_const_mul hf.differentiableAt]
      exact div_mul_cancel₀ _ hd
    refine ⟨s,hs,by simp [s,hz],?_,fun h => ?_⟩
    · have h : ContinuousAt (fun t => ‖a‖^2 * ‖f t‖) 0 := continuousAt_const.mul hf.continuousAt.norm
      filter_upwards [h.eventually_lt continuousAt_const (show ‖a‖^2 * ‖f 0‖ < 1 by simp [hz])] with t ht
      simp only [s,norm_mul,mul_pow]
      nlinarith only [mul_le_mul_of_nonneg_right ht.le (norm_nonneg (f t))]
    rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)] at h
    nlinarith only [h,abs_nonneg C,le_abs_self C,sq_nonneg |C|]
  obtain ⟨z,hz'⟩ := IsAlgClosed.exists_pow_nat_eq (f 0) (by decide : 0 < 2)
  have hn : z ≠ 0 := fun h => hz (by rw [← hz',h]; simp)
  obtain ⟨q,hq,_,_,hq'⟩ := ComplexGerms.Arc.power_inverse (by decide : 0 < 2) hn
  rw [hz'] at hq hq'
  let s := q ∘ f
  have hs : AnalyticAt ℂ s 0 := hq.comp hf
  have he : (fun t => s t * s t) =ᶠ[𝓝 0] f := by
    filter_upwards [hf.continuousAt.tendsto.eventually hq'] with t h
    exact (pow_two _).symm.trans h
  have ht : ∀ᶠ t in 𝓝 0, ‖s t‖^2 = ‖f t‖ := by
    filter_upwards [he] with t h
    rw [← h,norm_mul,pow_two]
  refine ⟨s,hs,ht.self_of_nhds,ht.mono fun _ h => h.le,fun h => ?_⟩
  have hh : fderiv ℂ f 0 v = 2 * s 0 * fderiv ℂ s 0 v := by
    rw [← he.fderiv_eq,fderiv_fun_mul hs.differentiableAt hs.differentiableAt,
      ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    ring
  rw [hh,norm_mul,norm_mul,mul_pow,mul_pow,ht.self_of_nhds]
  norm_num
  exact mul_le_mul_of_nonneg_left h (by positivity)

end ZilberPink.Sampling
