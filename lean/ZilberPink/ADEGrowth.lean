import ZilberPink.ADEDecay
import ZilberPink.ADEScalars

/-! # Estimates of polynomial growth from bounds on squared lengths -/

namespace ZilberPink.Coordinates.SplitLimit.GradedEnd

open Filter HodgeMinors
open scoped Topology

variable {α : Type} {l : Filter α} {x : α → ℝ} {f g : α → ℂ}

theorem Moderate.height (hx : Tendsto x l atTop) : Moderate l x (fun b => (x b:ℂ)) := by
  refine ⟨2,(inverse_height hx).congr' ?_⟩
  filter_upwards [hx.eventually (eventually_gt_atTop 0)] with b hb
  rw [pow_two,mul_assoc,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hb.ne'),mul_one]

theorem Moderate.height_power (hx : Tendsto x l atTop) (k : ℤ) : Moderate l x (fun b => (↑(x b^k):ℂ)) := by
  cases k with
  | ofNat k => simpa only [Int.ofNat_eq_natCast,zpow_natCast,Complex.ofReal_pow] using (height hx).pow hx k
  | negSucc k =>
    exact of_tendsto hx ((Complex.continuous_ofReal.tendsto 0).comp (neg_limit hx (by omega)))

theorem Moderate.smaller (hg : Moderate l x g) (he : ∀ᶠ b in l, ‖f b‖ ≤ ‖g b‖) : Moderate l x f := by
  obtain ⟨k,hk⟩ := hg
  refine ⟨k,squeeze_zero_norm' ?_ (show Tendsto (fun b => ‖(x b:ℂ)⁻¹^k * g b‖) l (𝓝 0) by
    simpa only [norm_zero] using hk.norm)⟩
  filter_upwards [he] with b hb
  rw [norm_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)

theorem Moderate.of_sq (hx : Tendsto x l atTop) {g : α → ℝ} (hg : Moderate l x (fun b => (g b:ℂ)))
    (he : ∀ᶠ b in l, ‖f b‖^2 ≤ g b) : Moderate l x f := by
  refine ((const hx 1).add hx hg).smaller ?_
  filter_upwards [he] with b hb
  have hp : ‖f b‖ ≤ 1 + g b := by nlinarith only [hb,sq_nonneg (‖f b‖-1/2)]
  simpa only [← Complex.ofReal_one,← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs] using
    hp.trans (le_abs_self _)

theorem Moderate.log {t : α → ℂ} (ht : Tendsto t l (𝓝[≠] 0)) :
    Moderate l (fun b => y (t b)) (fun b => logCoord (t b)) := by
  have hh := y_large ht
  refine ((const hh 1).add hh (height hh)).smaller ?_
  filter_upwards [hh.eventually (eventually_gt_atTop 0)] with b hb
  have he := Complex.norm_le_abs_re_add_abs_im (logCoord (t b))
  change ‖logCoord (t b)‖ ≤ _ + |y (t b)| at he
  rw [abs_of_pos hb] at he
  have hp : ‖logCoord (t b)‖ ≤ 1 + y (t b) := he.trans (add_le_add_left (logCoord_re _) _)
  simpa only [← Complex.ofReal_one,← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs] using
    hp.trans (le_abs_self _)

theorem Rapid.parameter {t : α → ℂ} (ht : Tendsto t l (𝓝[≠] 0)) : Rapid l (fun b => y (t b)) t := by
  intro k
  have hh := (logCoord_growth (ht.mono_right nhdsWithin_le_nhds) (ht.eventually self_mem_nhdsWithin)).small k
  have hs : Tendsto (fun b => ‖t b * logCoord (t b)^k‖) l (𝓝 0) := by
    simpa only [Function.comp_apply,norm_zero] using hh.norm
  refine squeeze_zero_norm' (Eventually.of_forall fun b => ?_) hs
  rw [norm_mul,norm_mul,norm_pow,norm_pow,Complex.norm_real,Real.norm_eq_abs,mul_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) _) (norm_nonneg _)

theorem Rapid.analytic {t : α → ℂ} (ht : Tendsto t l (𝓝[≠] 0)) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    Rapid l (fun b => y (t b)) (fun b => f (t b) - f 0) := by
  have hm := Moderate.of_tendsto (y_large ht)
    ((continuousAt_dslope_same.mpr hf.differentiableAt).tendsto.comp (ht.mono_right nhdsWithin_le_nhds))
  have hh := (parameter ht).mul (y_large ht) hm
  have he (b) : t b * (dslope f 0 ∘ t) b = f (t b) - f 0 := by
    simpa only [Function.comp_apply,sub_zero,smul_eq_mul] using sub_smul_dslope f 0 (t b)
  simpa only [he] using hh

end ZilberPink.Coordinates.SplitLimit.GradedEnd
