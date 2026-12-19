import ZilberPink.LegendreDeltaProduct

/-!
# The first coefficient of the Euler product
-/

namespace ZilberPink.Legendre.Delta

open Filter
open scoped Topology
noncomputable section

theorem unit_deriv : HasDerivAt unit (-24 : ℂ) 0 := by
  have ha : HasDerivAt unit (deriv unit 0) 0 :=
    (analytic_unit (by simp)).differentiableAt.hasDerivAt
  have hb : HasDerivAt (fun t : ℂ => (1-t)^24) (-24) 0 := by
    simpa using ((hasDerivAt_id (0:ℂ)).const_sub 1).pow 24
  have hc : Tendsto (fun t : ℂ => (unit t - (1-t)^24) / t) (𝓝[≠] 0) (𝓝 (deriv unit 0 - (-24))) := by
    simpa [smul_eq_mul,inv_mul_eq_div] using (ha.sub hb).tendsto_slope_zero
  have ht : Tendsto (fun t : ℂ => (unit t - (1-t)^24) / t) (𝓝[≠] 0) (𝓝 0) := by
    simpa using unit_asymptotic 1
  exact ha.congr_deriv (sub_eq_zero.mp (tendsto_nhds_unique hc ht))

def cuspFactor (t : ℂ) := unit (t^4) * unit t ^ 2 / unit (t^2) ^ 3

theorem cuspFactor_deriv : HasDerivAt cuspFactor (-48 : ℂ) 0 := by
  have h (k : ℕ) (hk : 2 ≤ k) : HasDerivAt (fun t : ℂ => unit (t^k)) 0 0 := by
    have ha : HasDerivAt (fun t : ℂ => t^k) 0 0 := by
      simpa [show k-1 ≠ 0 by omega] using (hasDerivAt_id (0:ℂ)).pow k
    simpa only [mul_zero] using unit_deriv.comp_of_eq 0 ha (by simp [show k ≠ 0 by omega])
  have hd := ((h 4 (by omega)).mul (unit_deriv.pow 2)).div ((h 2 (by omega)).pow 3) (by simp)
  exact hd.congr_deriv (by norm_num)

theorem analytic_cuspFactor : AnalyticAt ℂ cuspFactor 0 := by
  have hu := analytic_unit (q := 0) (by simp)
  have ha (k : ℕ) (hk : k ≠ 0) : AnalyticAt ℂ (fun t : ℂ => unit (t^k)) 0 :=
    hu.comp_of_eq (analyticAt_id.pow k) (by simp [hk])
  exact ((ha 4 (by decide)).mul (hu.pow 2)).div ((ha 2 (by decide)).pow 3) (by simp)

theorem h_mul_g_sq {z : ℂ} (hz : 0 < z.im) : h z * g z ^ 2 = 4096 * cuspFactor (nome z) := by
  have hd := disc_ne hz
  rw [disc_eq hz] at hd
  rw [h_eq hz,g_eq hz,cuspFactor]
  field_simp [nome_ne z,right_ne_zero_of_mul hd]

end
end ZilberPink.Legendre.Delta
