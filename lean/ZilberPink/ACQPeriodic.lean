import ZilberPink.ACHParameter
import ZilberPink.ACIBoundary
import ZilberPink.ACBMaximum

/-!
# Negative periodic potentials at large height
-/

namespace ZilberPink.Coordinates.WeightEstimate

open HodgeMinors PuncturedLine Complex Filter
open scoped Topology

noncomputable section

private def point (z : ℂ) := Complex.I + turn⁻¹ * z

private theorem point_upper {z : ℂ} (hz : ‖Complex.exp z‖ ≤ 1) : 0 < (point z).im := by
  have h : z.re ≤ 0 := by simpa [Complex.norm_exp] using hz
  have he : z = turn * (point z - Complex.I) := by
    rw [point,add_sub_cancel_left,mul_inv_cancel_left₀ turn_ne]
  have hh := congrArg Complex.re he
  simp [turn,Complex.mul_re,Complex.mul_im] at hh
  nlinarith only [h,hh,Real.pi_pos]

private theorem exp_eq {u : ℂ → ℝ} (hu : ∀ z : ℂ, 0 < z.im → u (z+1) = u z)
    {z t : ℂ} (hz : ‖Complex.exp z‖ ≤ 1) (he : Complex.exp z = Complex.exp t) : u (point z) = u (point t) := by
  refine periodic_of_exp (F := u ∘ point) ?_ hz he
  intro v hv
  have he' : point (v+turn) = point v + 1 := by unfold point; rw [mul_add,inv_mul_cancel₀ turn_ne,← add_assoc]
  simp only [Function.comp_apply,he',hu _ (point_upper hv)]

theorem bound_periodic {u : ℂ → ℝ} (hu : ∀ z : ℂ, 0 < z.im → u (z+1) = u z)
    (hh : ∀ (g : ℂ → ℂ) (x : ℂ), AnalyticAt ℂ g x → 0 < (g x).im →
      ContinuousAt (u ∘ g) x ∧ MaximumGerm (u ∘ g) x ∧ u (g x) < 0) :
    ∃ b C : ℝ, C < 0 ∧ ∀ z : ℂ, b < z.im → u z ≤ C := by
  let f := u ∘ point ∘ Complex.log
  have hv : ∀ᶠ t in 𝓝[≠] (0:ℂ), ContinuousAt f t ∧ MaximumGerm f t ∧ f t < 0 := by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 zero_lt_one)] with t ht hnorm
    obtain ⟨g,hg,hg'⟩ := exists_logBranch ht (show ‖t‖ < 1 by simpa using hnorm)
    let G := point ∘ g
    have hG : AnalyticAt ℂ G t := analyticAt_const.fun_add (analyticAt_const.fun_mul hg)
    have hpos : 0 < (G t).im := point_upper (by rw [hg'.self_of_nhds.2.2]; exact hg'.self_of_nhds.2.1)
    obtain ⟨hc,hm,hp⟩ := hh G t hG hpos
    have he : u ∘ G =ᶠ[𝓝 t] f := by
      filter_upwards [hg'] with s hs
      exact exp_eq hu (hs.2.2.symm ▸ hs.2.1) (hs.2.2.trans (Complex.exp_log hs.1).symm)
    exact ⟨hc.congr_of_eventuallyEq he.symm,hm.congr he,he.self_of_nhds ▸ hp⟩
  obtain ⟨C,hC,hf⟩ := eventually_le_negative hv
  obtain ⟨R,hR,hf⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hf)
  refine ⟨max 1 (1 - Real.log R / (2*Real.pi)),C,hC,fun z hz => ?_⟩
  let v := turn * (z - Complex.I)
  have he : point v = z := by rw [point,show v = _ * _ from rfl,inv_mul_cancel_left₀ turn_ne,add_sub_cancel]
  have hr : v.re = 2 * Real.pi * (1 - z.im) := by simp [v,turn,Complex.mul_re,Complex.mul_im]; ring
  have hpos : 0 < 2*Real.pi := by positivity
  have ht : ‖Complex.exp v‖ < R := by
    rw [Complex.norm_exp,← Real.exp_log hR,Real.exp_lt_exp,hr,mul_comm]
    exact (lt_div_iff₀ hpos).mp (by linarith only [(le_max_right _ _).trans_lt hz])
  have ht' : ‖Complex.exp v‖ ≤ 1 := by
    rw [Complex.norm_exp,Real.exp_le_one_iff,hr]
    exact mul_nonpos_of_nonneg_of_nonpos hpos.le (sub_nonpos.mpr ((le_max_left _ _).trans hz.le))
  rw [← he,exp_eq hu ht' (Complex.exp_log (Complex.exp_ne_zero v)).symm]
  exact hf (by simpa using ht) (Complex.exp_ne_zero _)

end
end ZilberPink.Coordinates.WeightEstimate
