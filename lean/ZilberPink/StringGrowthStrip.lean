import ZilberPink.ACQPlane
import ZilberPink.ACIBoundary
import ZilberPink.ACBMaximum

/-!
# Comparison on a periodic strip with prescribed boundary data

We use the same coordinates as in `ACQPeriodic`. The comparison
is independent of the height of the boundary line.
-/

namespace ZilberPink.Coordinates.WeightEstimate.Growth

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

private theorem height (z : ℂ) : z.re = 2 * Real.pi * (1 - (point z).im) := by
  have he : z = turn * (point z - Complex.I) := by
    rw [point,add_sub_cancel_left,mul_inv_cancel_left₀ turn_ne]
  nth_rw 1 [he]
  simp [turn,Complex.mul_re,Complex.mul_im]
  ring

theorem periodic {u : ℂ → ℝ} (hu : ∀ z : ℂ, 0 < z.im → u (z+1) = u z)
    (hh : ∀ (g : ℂ → ℂ) (x : ℂ), AnalyticAt ℂ g x → 0 < (g x).im →
      ContinuousAt (u ∘ g) x ∧ MaximumGerm (u ∘ g) x ∧ u (g x) < 0)
    {s B : ℝ} (hs : 1 < s) (hb : ∀ z : ℂ, z.im = s → |z.re| ≤ 1 → u z ≤ B)
    {z : ℂ} (hz : s ≤ z.im) : u z ≤ B := by
  let f := u ∘ point ∘ Complex.log
  let R := Real.exp (2*Real.pi*(1-s))
  have hp : 0 < 2*Real.pi := by positivity
  have hR : R < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hp (sub_neg.mpr hs))
  have hv (t : ℂ) (ht : t ≠ 0) (hnorm : ‖t‖ ≤ R) : ContinuousAt f t ∧ MaximumGerm f t ∧ f t ≤ 0 := by
    obtain ⟨g,hg,hg'⟩ := exists_logBranch ht (hnorm.trans_lt hR)
    let G := point ∘ g
    have hG : AnalyticAt ℂ G t := analyticAt_const.fun_add (analyticAt_const.fun_mul hg)
    have hpos : 0 < (G t).im := point_upper (by rw [hg'.self_of_nhds.2.2]; exact hg'.self_of_nhds.2.1)
    obtain ⟨hc,hm,hp⟩ := hh G t hG hpos
    have he : u ∘ G =ᶠ[𝓝 t] f := by
      filter_upwards [hg'] with s hs
      exact exp_eq hu (hs.2.2.symm ▸ hs.2.1) (hs.2.2.trans (Complex.exp_log hs.1).symm)
    exact ⟨hc.congr_of_eventuallyEq he.symm,hm.congr he,he.self_of_nhds ▸ hp.le⟩
  have hf (t : ℂ) (ht : ‖t‖ = R) : f t ≤ B := by
    have he := height (Complex.log t)
    rw [Complex.log_re,ht,show R = _ from rfl,Real.log_exp] at he
    have he' := mul_left_cancel₀ hp.ne' he
    have ht' : (point (Complex.log t)).im = s := by linarith only [he']
    apply hb _ ht'
    simpa only [point,Complex.add_re,Complex.I_re,zero_add,logCoord] using logCoord_re t
  let v := turn * (z - Complex.I)
  have he : point v = z := by rw [point,show v = _ * _ from rfl,inv_mul_cancel_left₀ turn_ne,add_sub_cancel]
  have ht : ‖Complex.exp v‖ ≤ R := by
    rw [Complex.norm_exp,height,he]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_left hz 1) hp.le)
  rw [← he,exp_eq hu (ht.trans hR.le) (Complex.exp_log (Complex.exp_ne_zero v)).symm]
  change f (Complex.exp v) ≤ B
  exact le_on_puncturedDisk (Real.exp_pos _) hv hf (Complex.exp_ne_zero _) ht

end
end ZilberPink.Coordinates.WeightEstimate.Growth
