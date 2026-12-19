import ZilberPink.YAScale

namespace ZilberPink.Trace

open Filter
open scoped Topology

/-- At a fixed parameter the height stays bounded. The number of extensions of
the base field enters only through the marking index. -/
theorem fixed_packet_small (D c L : ℕ) {θ h ε : ℝ} (hD : 0 < D) (hθ : 0 ≤ θ)
    (he : 2*L*θ < 1) (hh : 0 ≤ h) (hε : 0 < ε) :
    ∀ᶠ k : ℝ in atTop, ∀ i t : ℕ, 0 < i → i ≤ 2^(L*(c+2*width θ k)) →
      t ≤ width θ k + c →
      (1+h+Real.log k+(t+width θ k : ℕ))/((1/((D:ℝ)*i))*k) < ε := by
  let α := (1-2*L*θ)/2
  have hα : 0 < α := by unfold α; linarith
  have hu : α + 0 + 2*L*θ < 1 := by unfold α; linarith
  have h₀ : (0 : ℝ) < D := by exact_mod_cast hD
  have hl := (isLittleO_log_rpow_atTop hα).tendsto_div_nhds_zero.eventually
    (gt_mem_nhds (show (0:ℝ) < 1/(2*D) by positivity))
  filter_upwards [hl,Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1+h)),eventually_gt_atTop (0:ℝ),
    packet_small hθ (le_refl 0) c L hu hε] with k hl hk hp H i t hi hb ht
  have hi' : (0:ℝ) < i := by exact_mod_cast hi
  apply H h _ t hh (by positivity) (ht.trans (Nat.add_le_add_right (le_max_left _ _) _))
  have hm : (i:ℝ) ≤ 2^(L*(c+2*width θ k)) := by exact_mod_cast hb
  have hlog := (div_lt_div_iff₀ (Real.rpow_pos_of_pos hp α) (by positivity : (0:ℝ) < 2*D)).mp hl
  have hr : (1+h+Real.log k)*D ≤ k^α := by
    nlinarith only [hlog,mul_le_mul_of_nonneg_right hk h₀.le]
  calc
    _ = (i:ℝ) * ((1+h+Real.log k)*D) := by rw [one_div,div_inv_eq_mul]; ring
    _ ≤ (i:ℝ) * k^α := mul_le_mul_of_nonneg_left hr hi'.le
    _ ≤ _ := mul_le_mul_of_nonneg_right hm (by positivity)

end ZilberPink.Trace
