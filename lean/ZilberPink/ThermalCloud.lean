import ZilberPink.ThermalScale

namespace ZilberPink.Thermal

open Set Function Filter
open scoped Topology
noncomputable section

open MeasureTheory

def temperature (n B : ℝ) := (Real.sqrt (n*B))⁻¹

theorem temperature_pos {n B : ℝ} (hn : 0 < n) (hB : 0 < B) : 0 < temperature n B := by
  unfold temperature
  positivity

theorem temperature_sq {n B : ℝ} (hn : 0 < n) (hB : 0 < B) : (temperature n B)^2*(n*B) = 1 := by
  rw [temperature,inv_pow,Real.sq_sqrt (mul_pos hn hB).le,inv_mul_cancel₀ (mul_pos hn hB).ne']

theorem temperature_limit {n : ℝ} (hn : 0 < n) : Tendsto (temperature n) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp (tendsto_id.const_mul_atTop hn))

theorem dyadic_mode {τ a : ℝ} (ht : 0 < τ) (ha : τ ≤ a) :
    ∃ d : ℕ, a ≤ τ * 2^d ∧ τ * 2^d < 2*a := by
  have h : 1 ≤ a / τ := (le_div_iff₀ ht).mpr (by simpa using ha)
  obtain ⟨d,h₁,h₂⟩ := exists_nat_pow_near h (show (1:ℝ)<2 by norm_num)
  rw [le_div_iff₀ ht] at h₁
  rw [div_lt_iff₀ ht] at h₂
  rcases h₁.eq_or_lt with he | hl
  · exact ⟨d,by linarith,by linarith⟩
  refine ⟨d+1,by linarith,?_⟩
  rw [pow_succ]
  linarith only [hl]

theorem Scale.exists_mode (t : Scale) (he : 0 < t.eta) {n : ℝ} (hn : 0 < n) :
    ∀ᶠ B : ℝ in atTop, ∃ d : ℕ, t.eta*Real.sqrt t.r ≤ temperature n B * 2^d ∧
      temperature n B * 2^d < 2*t.eta*Real.sqrt t.r := by
  have hr := mul_pos he (Real.sqrt_pos.mpr t.r_pos)
  filter_upwards [eventually_gt_atTop 0,(temperature_limit hn).eventually (gt_mem_nhds hr)] with B hB ha
  simpa only [mul_assoc] using dyadic_mode (temperature_pos hn hB) ha.le

/-- A fixed multiple of log(D+1) for the mode register disappears.
The bound holds simultaneously for all admissible D at each B. -/
theorem negligible_modes {n : ℝ} (hn : 0 < n) (a w c : ℝ) (hw : 0 ≤ w) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ B : ℝ in atTop, ∀ D ≥ (0:ℝ), temperature n B * D ≤ a →
      (temperature n B)^2 * (w*Real.log (D+1)+c) ≤ ε := by
  have ht := temperature_limit hn
  have hv := ((ht.mul_const (w*a)).add ((ht.pow 2).mul_const c))
  norm_num only [zero_mul,zero_pow,add_zero] at hv
  filter_upwards [eventually_gt_atTop 0,hv.eventually (gt_mem_nhds he)] with B hB hb D hD hd
  have hp := temperature_pos hn hB
  have hl := Real.log_le_sub_one_of_pos (show 0 < D+1 by positivity)
  linarith only [hb,mul_le_mul_of_nonneg_left hl (mul_nonneg (sq_nonneg (temperature n B)) hw),
    mul_le_mul_of_nonneg_left hd (mul_nonneg hp.le hw)]

/-- The two budgets can use different numbers of bits per copy.
An offset and the mode cost may depend on the fixed outer scale and replica. -/
theorem Scale.dimensions (t : Scale) {n : ℝ} (hn : 0 < n)
    (C w c : ℝ) (hw : 0 ≤ w) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ B : ℝ in atTop, ∀ D ≥ (0:ℝ), temperature n B * D ≤ 2*t.eta*Real.sqrt t.r →
      ∀ L H : ℝ, L ≤ n*B*C*(t.m+t.r) + w*Real.log (D+1)+c → H ≤ n*B*C*t.r+w*Real.log (D+1)+c →
        (temperature n B)^2 * L ≤ C*(t.m+t.r)+ε ∧ (temperature n B)^2 * H ≤ C*t.r+ε := by
  filter_upwards [eventually_gt_atTop 0,negligible_modes hn (2*t.eta*Real.sqrt t.r) w c hw he]
    with B hB hm D hD hd L H hL hH
  have hl (x y : ℝ) (h : y ≤ n*B*C*x + w*Real.log (D+1)+c) :
      (temperature n B)^2*y ≤ C*x+ε := by
    have hs := congrArg (fun z : ℝ => z*(C*x)) (temperature_sq hn hB)
    linarith only [hs,hm D hD hd,mul_le_mul_of_nonneg_left h (sq_nonneg (temperature n B))]
  exact ⟨hl _ _ hL,hl _ _ hH⟩

theorem Scale.eventually_fits (t : Scale) {n C : ℝ} (hn : 0 < n) (hC : 1 ≤ C)
    (A w c : ℝ) (hw : 0 ≤ w) :
    ∀ᶠ B : ℝ in atTop, ∀ D ≥ (0:ℝ), temperature n B * D ≤ 2*t.eta*Real.sqrt t.r →
      ∀ (I Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) (S : Sectors μ I) (R : ℝ),
        S.tau = temperature n B → S.flags ≤ C → S.logQ ≤ C → t.signal ≤ C*R →
        S.logD ≤ n*B*C*(t.m+t.r)+w*Real.log (D+1)+c → S.budget ≤ A+C*(1+t.h+t.m)*D →
        S.Fits t (C+1) R := by
  have ht := temperature_limit hn
  have he : Tendsto (fun B => temperature n B*A) atTop (𝓝 0) := by simpa using ht.mul_const A
  filter_upwards [t.dimensions hn C w c hw zero_lt_one,ht.eventually (gt_mem_nhds zero_lt_one),
    he.eventually (gt_mem_nhds zero_lt_one)] with B hB ht' he' D hD hd I Ω _ μ S R hτ hf hq hr hl hp
  have hg := (hB D hD hd _ _ hl le_rfl).1
  have hc := zero_le_one.trans hC
  have hR := pos_of_mul_pos_right (t.signal_pos.trans_le hr) hc
  rw [← hτ] at he' ht' hd hg
  refine ⟨by linarith,by linarith,ht'.le,by linarith,by linarith,by linarith [t.m_pos,t.r_one],?_⟩
  apply S.price_of_slope (A := A) (D := D) (by linarith) _ he'.le hd
  linarith only [hp,mul_nonneg t.size_pos.le hD]

end
end ZilberPink.Thermal
