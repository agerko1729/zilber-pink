import ZilberPink.LegendreODEIntegral
import ZilberPink.LegendreRadical

/-!
# Strict increase of the complete elliptic integral on the real parameter interval
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

variable {z : ℂ}

theorem deriv_K_re_pos (h : z ∈ domain) (hz : z.im = 0) : 0 < (deriv K z).re := by
  have hc : Continuous (firstKernel z) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    let g := fun t : ℝ => (z,t)
    have hg : ContinuousAt g t := continuousAt_const.prodMk continuousAt_id
    have hh : ContinuousAt (uncurry firstKernel) (g t) := (kernel_continuity h t).2.1
    exact hh.comp hg
  have hr (t : ℝ) : (rad z t).im = 0 := by simp [rad_im,hz]
  have hp (t : ℝ) : 0 < (rad z t).re := (Complex.mem_slitPlane_iff.mp (rad_mem h t)).resolve_right (by simp [hr])
  have he (t : ℝ) : (firstKernel z t).re = (kernel z t).re * (Real.sin t)^2 / (2*(rad z t).re) := by
    have ha : rad z t = ((rad z t).re:ℂ) := by apply Complex.ext <;> simp [hr]
    unfold firstKernel
    rw [ha,← Complex.ofReal_pow,← Complex.ofReal_ofNat,← Complex.ofReal_mul,div_eq_mul_inv,← Complex.ofReal_inv]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,div_eq_mul_inv]
  have he' : (∫ t in (0:ℝ)..Real.pi/2, (firstKernel z t).re) = (∫ t in (0:ℝ)..Real.pi/2, firstKernel z t).re :=
    Complex.reCLM.intervalIntegral_comp_comm (hc.intervalIntegrable _ _)
  rw [(hasDerivAt_K h).deriv,← he']
  have h₀ := half_pos Real.pi_pos
  refine intervalIntegral.integral_pos h₀ (Complex.continuous_re.comp hc).continuousOn
    (fun t _ => ?_) ⟨Real.pi/2,⟨h₀.le,le_rfl⟩,?_⟩
  · rw [he]
    exact div_nonneg (mul_nonneg (kernel_pos h t).le (sq_nonneg _)) (mul_pos (by norm_num) (hp t)).le
  rw [he,Real.sin_pi_div_two,one_pow,mul_one]
  exact div_pos (kernel_pos h _) (mul_pos (by norm_num) (hp _))

theorem K_deriv_pos : 0 < (deriv K (1/2)).re :=
  deriv_K_re_pos (by norm_num [mem_domain,Complex.div_re]) (by norm_num [Complex.div_im])

end
end ZilberPink.Legendre
