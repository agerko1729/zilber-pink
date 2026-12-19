import ZilberPink.ACALeading
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Growth of a logarithm with bounded imaginary part
-/

namespace ZilberPink.Coordinates.LogPolynomial

open Filter Set
open scoped Topology

variable {α : Type*} {l : Filter α} {t L : α → ℂ}

theorem Growth.of_log (ht : Tendsto t l (𝓝 0)) {C : ℝ} (he : ∀ᶠ x in l, Complex.exp (L x) = t x)
    (hb : ∀ᶠ x in l, |(L x).im| ≤ C) : Growth l t L := by
  let s := fun x => -(L x).re
  have hs : Tendsto s l atTop := by
    refine tendsto_atTop.2 fun a => ?_
    filter_upwards [he,ht.eventually (Metric.ball_mem_nhds _ (Real.exp_pos (-a)))] with x hx hz
    change dist (t x) 0 < _ at hz
    rw [dist_zero_right,← hx,Complex.norm_exp,Real.exp_lt_exp] at hz
    exact (le_neg.mpr hz.le)
  have hle : ∀ᶠ x in l, ‖L x‖ ≤ 2 * s x := by
    filter_upwards [hb,hs.eventually (eventually_ge_atTop C),hs.eventually (eventually_ge_atTop 0)] with x hb hc hd
    have hu := Complex.norm_le_abs_re_add_abs_im (L x)
    rw [abs_of_nonpos (neg_nonneg.mp hd)] at hu
    exact hu.trans ((add_le_add_right (hb.trans hc) _).trans_eq (two_mul _).symm)
  refine ⟨ht,he.mono fun x hx => hx ▸ Complex.exp_ne_zero _,?_,fun k => ?_⟩
  · exact tendsto_atTop_mono (fun x => (neg_le_abs _).trans (Complex.abs_re_le_norm _)) hs
  have hz : Tendsto (fun x => 2^k * (s x ^ k * Real.exp (-s x))) l (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero] using
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp hs).const_mul (2^k)
  refine squeeze_zero_norm' ?_ hz
  filter_upwards [he,hle] with x he hle
  rw [norm_mul,norm_pow,← he,Complex.norm_exp]
  have hx : (L x).re = -s x := (neg_neg _).symm
  rw [hx]
  calc
    _ ≤ Real.exp (-s x) * (2*s x)^k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hle k) (Real.exp_pos _).le
    _ = _ := by rw [mul_pow]; ring

theorem Growth.log (ht : Tendsto t l (𝓝 0)) (hn : ∀ᶠ x in l, t x ≠ 0) :
    Growth l t (Complex.log ∘ t) :=
  of_log ht (C := Real.pi) (hn.mono fun _ hx => Complex.exp_log hx) (Eventually.of_forall fun x => by
    simpa only [Function.comp_apply,Complex.log_im] using Complex.abs_arg_le_pi (t x))

end ZilberPink.Coordinates.LogPolynomial
