import ZilberPink.CMSeparateParameters
import ZilberPink.CMSeparateNorm
import ZilberPink.LegendreLocalRank

/-!
# Polynomial separation from a fixed exceptional parameter

Near an exceptional parameter, test the period in the same local
marking against the fixed integral quadratic of the central period.
Local injectivity gives nonvanishing off the center. The derivative
bound in that chart and the lattice lower bound give a separation
of order $1/\sqrt m$ in the parameter.
-/

namespace ZilberPink.Legendre

open Set Filter
open scoped Topology
noncomputable section

variable {c : ℂ}

private theorem parameter_separation_near (hc : c ∈ exceptional) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in 𝓝 c, ∀ m, x ∈ parameterPoints m → x ≠ c →
      C ≤ Real.sqrt m * ‖x-c‖ := by
  let i := Patch.pick c
  have hi : c ∈ i.region := Patch.covers hc.1 hc.2.1
  have ha := i.analytic_value hi
  obtain ⟨n,_,a,b,d,h,_⟩ := CM.exists_primitivePoints (i.positive_value hi) hc.2.2
  let G := CM.quad a b d ∘ i.value
  have hg : AnalyticAt ℂ G c := (CM.analytic_quad _ _ _ _).comp ha
  have he : G c = 0 := h.root
  obtain ⟨K,hK,hl⟩ := hg.differentiableAt.isBigO_sub.exists_pos
  let R := fun x => 2 * (i.value x).im * min (i.value x).im 1
  have hp : 0 < R c := mul_pos (mul_pos (by norm_num) h.upper) (lt_min h.upper zero_lt_one)
  have hv := Complex.continuous_im.continuousAt.comp ha.continuousAt
  have hR : ContinuousAt R c := (continuousAt_const.mul hv).mul (hv.min continuousAt_const)
  have ht : ∀ᶠ x in 𝓝 c, R c / 2 < R x :=
    continuousAt_const.eventually_lt hR (half_lt_self hp)
  have hInv := ha.hasStrictDerivAt.eventually_left_inverse (i.deriv_value_ne hi)
  refine ⟨(R c / 2)/K,div_pos (half_pos hp) hK,?_⟩
  filter_upwards [i.isOpen.mem_nhds hi,ht,hInv,hl.bound] with x hxi ht hleft hb m hx hx'
  have hn : i.value x ≠ i.value c := by
    intro heq
    rw [heq,hInv.self_of_nhds] at hleft
    exact hx' hleft.symm
  have hd := CM.quad_lower (parameterPoints_patch hx hxi) (h.quad_ne (i.positive_value hxi) hn)
  change ‖G x - G c‖ ≤ K * ‖x-c‖ at hb
  rw [he,sub_zero] at hb
  apply (div_le_iff₀ hK).mpr
  calc
    _ ≤ R x := ht.le
    _ ≤ Real.sqrt m * ‖G x‖ := hd
    _ ≤ Real.sqrt m * (K * ‖x-c‖) := mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _)
    _ = _ := by ring

theorem parameter_separation_sqrt (hc : c ∈ exceptional) :
    ∃ C : ℝ, 0 < C ∧ ∀ m x, x ∈ parameterPoints m → x ≠ c → C ≤ Real.sqrt m * ‖x-c‖ := by
  obtain ⟨K,hK,h⟩ := parameter_separation_near hc
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨min K r,lt_min hK hr,fun m x hx hn => ?_⟩
  by_cases he : x ∈ Metric.ball c r
  · exact (min_le_left _ _).trans (hb he m hx hn)
  have hl : r ≤ ‖x-c‖ := by simpa only [Metric.mem_ball,dist_eq_norm,not_lt] using he
  have hm : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from parameterPoints_pos hx)
  exact ((min_le_right _ _).trans hl).trans
    (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_sqrt.mpr hm))

theorem parameter_separation (hc : c ∈ exceptional) :
    ∃ C : ℝ, 0 < C ∧ ∀ m x, x ∈ parameterPoints m → x ≠ c → C ≤ (m:ℝ) * ‖x-c‖ := by
  obtain ⟨C,hC,h⟩ := parameter_separation_sqrt hc
  refine ⟨C,hC,fun m x hx hn => ?_⟩
  have hm : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from parameterPoints_pos hx)
  have hl : Real.sqrt m ≤ m := Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  exact (h m x hx hn).trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _))

end
end ZilberPink.Legendre
