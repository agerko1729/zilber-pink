import ZilberPink.LegendreDeltaInvariant
import ZilberPink.LegendreDerivative

/-!
# A discriminant quotient expression for the classical j-invariant
-/

namespace ZilberPink.Legendre

open Filter
open scoped Topology
noncomputable section

theorem tau_half : tau (1/2) = Complex.I := by
  rw [tau,show 1 - (1/2 : ℂ) = 1/2 by norm_num,div_self (K_ne cut_half.1),mul_one]

namespace Delta

theorem J_mul_h {z : ℂ} (hz : 0 < z.im) : (J z + 768)*h z = (h z + 16)^3 := by
  have ha : AnalyticOnNhd ℂ (fun z : ℂ => (J z + 768)*h z) {z | 0 < z.im} :=
    fun z h₀ => ((modular_J.analytic z h₀).add analyticAt_const).mul (analytic_h h₀)
  have hb : AnalyticOnNhd ℂ (fun z : ℂ => (h z + 16)^3) {z | 0 < z.im} :=
    fun _ h₀ => ((analytic_h h₀).add analyticAt_const).pow 3
  apply ha.eqOn_of_preconnected_of_eventuallyEq hb (convex_halfSpace_im_gt 0).isPreconnected
    (tau_upper cut_half.1 cut_half.2) _ hz
  change ∀ᶠ w in 𝓝 (tau (1/2)), (J w + 768)*h w = (h w + 16)^3
  rw [← (analytic_tau cut_half).hasStrictDerivAt.map_nhds_eq (tau_deriv_ne cut_half),eventually_map]
  filter_upwards [open_cut.mem_nhds cut_half] with x hx
  rw [J_tau hx,h_tau hx,jInvariant]
  field_simp [cut_ne_zero hx,sub_ne_zero.mpr (cut_ne_one hx).symm]
  ring

theorem J_I : J Complex.I + 768 = 1728 := by
  rw [← tau_half,J_tau cut_half]
  norm_num [jInvariant]

end Delta
end
end ZilberPink.Legendre
