import ZilberPink.ACALog

/-! # The upper half-plane convention for the logarithm -/

namespace ZilberPink.Coordinates.LogPolynomial.Growth

open Filter
open scoped Topology

variable {α : Type} {l : Filter α} {t z : α → ℂ}

theorem scale (h : Growth l t z) {a : ℂ} (ha : a ≠ 0) : Growth l t (fun x => a * z x) := by
  refine ⟨h.zero,h.ne,?_,fun k => ?_⟩
  · simpa only [norm_mul] using h.large.const_mul_atTop (norm_pos_iff.mpr ha)
  have ht := (h.small k).const_mul (a^k)
  rw [mul_zero] at ht
  refine ht.congr' (Eventually.of_forall fun x => ?_)
  change a ^ k * (t x * z x ^ k) = t x * (a * z x)^k
  rw [mul_pow,mul_left_comm]

theorem of_upper_halfplane {a B : ℝ} (ha : 0 < a) (ht : Tendsto t l (𝓝 0))
    (he : ∀ᶠ x in l, Complex.exp ((a : ℂ) * Complex.I * z x) = t x)
    (hb : ∀ᶠ x in l, |(z x).re| ≤ B) :
    Growth l t z ∧ Tendsto (fun x => (z x).im) l atTop := by
  let A : ℂ := (a : ℂ) * Complex.I
  have hA : A ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne') Complex.I_ne_zero
  have hr (x) : (A * z x).re = -(a * (z x).im) := by simp [A,Complex.mul_re,Complex.mul_im]
  have hi (x) : (A * z x).im = a * (z x).re := by simp [A,Complex.mul_re,Complex.mul_im]
  have h : Growth l t (fun x => A * z x) := by
    refine of_log ht (C := a * B) he ?_
    filter_upwards [hb] with x hx
    rw [hi,abs_mul,abs_of_pos ha]
    exact mul_le_mul_of_nonneg_left hx ha.le
  refine ⟨?_,tendsto_atTop.2 fun c => ?_⟩
  · simpa only [← mul_assoc,inv_mul_cancel₀ hA,one_mul] using h.scale (inv_ne_zero hA)
  filter_upwards [he,ht.eventually (Metric.ball_mem_nhds _ (Real.exp_pos (-(a*c))))] with x hx ht
  change dist (t x) 0 < _ at ht
  change Complex.exp (A * z x) = t x at hx
  rw [dist_zero_right,← hx,Complex.norm_exp,hr,Real.exp_lt_exp,neg_lt_neg_iff] at ht
  exact (lt_of_mul_lt_mul_left ht ha.le).le

end ZilberPink.Coordinates.LogPolynomial.Growth
