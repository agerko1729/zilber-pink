import Mathlib.Analysis.Complex.AbsMax

/-!
# Quotients of a squared holomorphic norm by a weight

At each ordinary point one may choose a different local
presentation. The denominator attains a local maximum there.
-/

namespace ZilberPink.Coordinates.WeightedDisk

open Set Filter
open scoped Topology

variable {q : ℂ → ℝ} {z : ℂ}

/-- The scalar maximum and continuity properties used to count zeros. -/
structure Test (q : ℂ → ℝ) (z : ℂ) : Prop where
  nonneg : 0 ≤ q z
  continuous : ContinuousAt q z
  divide : q z = 0 → ContinuousAt (fun t => q t / ‖t - z‖) z
  max : ∀ g : ℂ → ℂ, AnalyticAt ℂ g z → IsLocalMax (fun t => q t * ‖g t‖) z →
    ∀ᶠ t in 𝓝 z, q t * ‖g t‖ = q z * ‖g z‖

theorem Test.of_weight {f : ℂ → ℂ} {D : ℂ → ℝ} (hf : AnalyticAt ℂ f z)
    (hd : ContinuousAt D z) (hp : 0 < D z) (hm : IsLocalMax D z)
    (he : ∀ᶠ t in 𝓝 z, q t = ‖f t‖ ^ 2 / D t) : Test q z := by
  have he₀ : q z = ‖f z‖ ^ 2 / D z := he.self_of_nhds
  have hn : 0 ≤ q z := he₀.symm ▸ div_nonneg (sq_nonneg _) hp.le
  have hc : ContinuousAt q z := ((hf.continuousAt.norm.pow 2).div hd hp.ne').congr_of_eventuallyEq he
  refine ⟨hn,hc,?_,fun g hg hx => ?_⟩
  · intro hz
    have hzero : f z = 0 := by
      simpa [hp.ne'] using he₀.symm.trans hz
    have hu := (continuousAt_dslope_same.mpr hf.differentiableAt).norm
    refine ((hu.mul hf.continuousAt.norm).div hd hp.ne').congr_of_eventuallyEq ?_
    filter_upwards [he] with t ht
    by_cases htz : t = z
    · simp [htz,hzero]
    have hh : ‖t - z‖ * ‖dslope f z t‖ = ‖f t‖ := by
      rw [← norm_mul,← smul_eq_mul,sub_smul_dslope,hzero,sub_zero]
    change q t / ‖t-z‖ = ‖dslope f z t‖ * ‖f t‖ / D t
    rw [ht,pow_two,div_right_comm,← hh,mul_assoc,mul_div_cancel_left₀ _
      (norm_ne_zero_iff.mpr (sub_ne_zero.mpr htz))]
  let F := fun t => (f t)^2 * g t
  have hF : AnalyticAt ℂ F z := (hf.pow 2).fun_mul hg
  have hb : ∀ᶠ t in 𝓝 z, 0 < D t := hd.eventually (lt_mem_nhds hp)
  have hh : ∀ᶠ t in 𝓝 z, q t * ‖g t‖ = ‖F t‖ / D t := by
    filter_upwards [he] with t ht
    simp only [F,norm_mul,norm_pow,ht,div_mul_eq_mul_div]
  have hh₀ := hh.self_of_nhds
  have hmax : IsLocalMax (norm ∘ F) z := by
    filter_upwards [hx,hm,hb,hh] with t ht hd' hp' ht'
    change q t * ‖g t‖ ≤ q z * ‖g z‖ at ht
    rw [ht',hh₀] at ht
    exact (div_le_div_iff_of_pos_right hp).mp
      ((div_le_div_of_nonneg_left (norm_nonneg _) hp' hd').trans ht)
  have hc' := Complex.norm_eventually_eq_of_isLocalMax
    (hF.eventually_analyticAt.mono fun _ ha => ha.differentiableAt) hmax
  filter_upwards [hx,hm,hb,hh,hc'] with t ht hd' hp' ht' hc''
  apply le_antisymm ht
  change q z * ‖g z‖ ≤ q t * ‖g t‖
  rw [hh₀,ht',hc'']
  exact div_le_div_of_nonneg_left (norm_nonneg _) hp' hd'

end ZilberPink.Coordinates.WeightedDisk
