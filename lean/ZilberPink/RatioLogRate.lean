import ZilberPink.RatioLogUniform

/-!
# Comparing the logarithm estimate with exponential cusp growth
-/

namespace ZilberPink.RatioLog

open Filter Set CauchyJet
open scoped Topology
noncomputable section

def width (n : ℕ) := (Nat.log 2 n + 1)*3
def rate (n : ℕ) := b ((width n)^12)

theorem log_top : Tendsto (Nat.log 2) atTop atTop :=
  tendsto_atTop.mpr fun k => (eventually_ge_atTop (2^k)).mono fun _ hn => Nat.le_log_of_pow_le (by decide) hn

theorem width_top : Tendsto width atTop atTop :=
  tendsto_atTop.mpr fun k => (log_top.eventually (eventually_ge_atTop k)).mono fun n hn => by
    unfold width
    omega

theorem width_bound (n : ℕ) : (n+1)^3 ≤ 2^width n := by
  rw [width,pow_mul]
  exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n) 3

theorem rate_one (n : ℕ) : 1 ≤ rate n := b_one _
theorem rate_pos (n : ℕ) : 0 < rate n := b_pos _

theorem le_rate (n : ℕ) : (n:ℝ) ≤ rate n := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have he : (n:ℝ) ≤ b (Nat.log 2 n + 1) := by unfold b; exact_mod_cast h.le
  refine he.trans (b_mono (le_trans (show Nat.log 2 n + 1 ≤ width n by unfold width; omega) ?_))
  exact Nat.le_self_pow (by decide) _

theorem width_small (B : ℝ) : ∀ᶠ n : ℕ in atTop, B*(width n:ℝ)^12 < Real.sqrt n := by
  filter_upwards [eventually_ge_atTop 2,log_top.eventually (power_large (B^2*6^24) 24)] with n hn hh
  have hp : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hn
  have hw : (width n:ℝ) ≤ 6*(Nat.log 2 n:ℝ) := by
    exact_mod_cast (show width n ≤ 6*Nat.log 2 n by unfold width; omega)
  have hb : b (Nat.log 2 n) ≤ (n:ℝ) := by
    unfold b
    exact_mod_cast Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
  have h : (B*(width n:ℝ)^12)^2 < (n:ℝ) := calc
    _ = B^2*(width n:ℝ)^24 := by ring
    _ ≤ B^2*(6*(Nat.log 2 n:ℝ))^24 := by gcongr
    _ = B^2*6^24*(Nat.log 2 n:ℝ)^24 := by ring
    _ < _ := hh.trans_le hb
  exact (le_abs_self _).trans_lt ((sq_lt_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
    (by rw [sq_abs,Real.sq_sqrt (by positivity)]; exact h))

theorem exp_gain {a : ℝ} (ha : 0 < a) (C : ℝ) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, C * rate n ^ k < Real.exp (a * Real.sqrt n) := by
  obtain ⟨N,hN⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually
    (eventually_ge_atTop C)).exists
  filter_upwards [width_small (((N+k:ℕ):ℝ)*Real.log 2/a)] with n hn
  have hp : 0 < width n ^ 12 := by unfold width; positivity
  have h : N+width n^12*k ≤ (N+k)*width n^12 := by
    rw [add_mul,mul_comm k]
    gcongr
    exact Nat.le_mul_of_pos_right _ hp
  have hr : ((N+k:ℕ):ℝ)*(width n:ℝ)^12 * Real.log 2 < a*Real.sqrt n := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ ha] at hn
    linarith only [hn]
  calc
    _ ≤ b N * rate n ^ k := mul_le_mul_of_nonneg_right hN (pow_nonneg (rate_pos _).le _)
    _ = b (N+width n^12*k) := by rw [b_add,b_mul,rate]
    _ ≤ b ((N+k)*width n^12) := b_mono h
    _ = Real.exp (((N+k:ℕ):ℝ)*(width n:ℝ)^12 * Real.log 2) := by
      rw [← Nat.cast_pow,← Nat.cast_mul,Real.exp_nat_mul,Real.exp_log (by norm_num)]
      rfl
    _ < _ := Real.exp_lt_exp.mpr hr

end
end ZilberPink.RatioLog
