import ZilberPink.ACIDisk
import ZilberPink.ACBPower

/-!
# Bounded metric distortion at large height

Any fixed number of consecutive deck translates
eventually lies in the disk of uniform comparison.
-/

namespace ZilberPink.Coordinates.DiskMetric

open Set Filter PuncturedLine Energy.Hermitian.EndCover
open scoped Topology

variable {d : ℕ} {w : ℤ} {a : Fin d → ℤ} {Q : Matrix (Fin d) (Fin d) ℚ} {H : ℂ → Mat d}

private theorem horizontal_add {x z : ℂ} (h : HorizontalAt w a Q H (x+z)) :
    HorizontalAt w a Q (fun u => H (x+u)) z := by
  obtain ⟨hp,F,hf⟩ := h
  refine ⟨hp,F,?_⟩
  simpa only [Function.comp_def,PuncturedLine.center,add_assoc] using hf

theorem exists_height (w : ℤ) (a : Fin d → ℤ) (c : ℝ) (N : ℕ) :
    ∃ b : ℝ, 0 < b ∧ ∀ (Q : Matrix (Fin d) (Fin d) ℚ) (H : ℂ → Mat d),
      (∀ z ∈ upper, HorizontalAt w a Q H z) → ∀ z : ℂ, b < z.im → ∀ m ≤ N, ∀ v, star v = v →
        sq w a Q (H (z + ((m*c : ℝ) : ℂ))) v ≤ 5/4 * sq w a Q (H z) v := by
  obtain ⟨L,hL,h⟩ := exists_disk_bound w a
  let s := N * |c| + 1
  have hs : 0 < s := by unfold s; positivity
  refine ⟨L*s,mul_pos (by linarith only [hL]) hs,fun Q H ha z hz m hm v hv => ?_⟩
  have hc : Controlled w a Q (fun t => H (z+t)) s := by
    apply h _ _ _ hs
    intro t ht
    have ht' : z+t ∈ upper := by
      change 0 < z.im + t.im
      linarith only [neg_le_of_abs_le (Complex.abs_im_le_norm t),ht,hz]
    filter_upwards [(continuousAt_const.add continuousAt_id).eventually (isOpen_upper.mem_nhds ht')] with u hu
    exact horizontal_add (ha _ hu)
  have hu : ‖((m*c : ℝ) : ℂ)‖ ≤ s := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (abs_nonneg c)).trans (le_add_of_nonneg_right zero_le_one)
  simpa only [add_zero] using hc _ hu v hv

theorem eventually_high_parameter (p : ℂ) {r k : ℝ} (hr : 0 < r) (hk : 0 < k) (b : ℝ) :
    ∀ᶠ t in 𝓝[≠] p, ∃ z : ℂ, b < z.im ∧ param p r k z = t := by
  have h : 0 < r * Real.exp (k * (1-b)) := by positivity
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds p h)] with t hn ht
  let q := (t-p) / ((r : ℂ) * Complex.I)
  have hq : q ≠ 0 := div_ne_zero (sub_ne_zero.mpr hn) (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') Complex.I_ne_zero)
  let z := logParameter k 1 (Complex.log q)
  have he : param p r k z = t := by
    rw [show z = _ from rfl,param_logParameter p r hk.ne',Complex.exp_log hq,powerDisk,pow_one]
    have hc : (r : ℂ) * Complex.I ≠ 0 := by simp [hr.ne']
    simp [q,mul_div_cancel₀ _ hc]
  refine ⟨z,?_,he⟩
  rw [Metric.mem_ball,dist_eq_norm,← he,param_norm p hr] at ht
  have hu := lt_of_mul_lt_mul_left (Real.exp_lt_exp.mp (lt_of_mul_lt_mul_left ht hr.le)) hk.le
  linarith only [hu]

theorem parameter_period (p : ℂ) {r k : ℝ} (hk : 0 < k) (z : ℂ) (m : ℕ) :
    param p r k (z + ((m * stride k : ℝ) : ℂ)) = param p r k z := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ,add_mul,one_mul,Complex.ofReal_add,← add_assoc,param_stride p hk.ne',ih]

end ZilberPink.Coordinates.DiskMetric
