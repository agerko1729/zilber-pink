import ZilberPink.RatioLogRate

/-!
# Logarithmic degree and denominator estimates on the cusp scale
-/

namespace ZilberPink.Schneider

open Filter Set RatioLog
open scoped Topology
noncomputable section

/-- Separation by an exponential of a power of the logarithmic input bound. -/
def DegreeGap (z : ℂ) (D : ℕ) : Prop :=
  ∃ d : ℕ, ∀ᶠ m : ℕ in atTop, ∀ w : ℂ, 0 < w.im → Bounded w D m → (b (m^d))⁻¹ ≤ ‖w-z‖

def cost (d n : ℕ) := b (width n^d)

private theorem growth (d : ℕ) (B : ℝ) : ∀ᶠ n : ℕ in atTop, B*(width n:ℝ)^d < Real.sqrt n := by
  filter_upwards [eventually_ge_atTop 2,log_top.eventually (power_large (B^2*6^(d*2)) (d*2))] with n hn hh
  have hp : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hn
  have hw : (width n:ℝ) ≤ 6*(Nat.log 2 n:ℝ) := by
    exact_mod_cast (show width n ≤ 6*Nat.log 2 n by unfold width; omega)
  have hb : b (Nat.log 2 n) ≤ (n:ℝ) := by
    unfold b
    exact_mod_cast Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
  have h : (B*(width n:ℝ)^d)^2 < (n:ℝ) := calc
    _ = B^2*(width n:ℝ)^(d*2) := by rw [mul_pow,pow_mul]
    _ ≤ B^2*(6*(Nat.log 2 n:ℝ))^(d*2) := by gcongr
    _ = B^2*6^(d*2)*(Nat.log 2 n:ℝ)^(d*2) := by rw [mul_pow,mul_assoc]
    _ < _ := hh.trans_le hb
  exact (le_abs_self _).trans_lt ((sq_lt_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
    (by rw [sq_abs,Real.sq_sqrt (by positivity)]; exact h))

theorem growth_gain (d : ℕ) {a : ℝ} (ha : 0 < a) (C : ℝ) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, C * cost d n ^ k < Real.exp (a * Real.sqrt n) := by
  obtain ⟨N,hN⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually
    (eventually_ge_atTop C)).exists
  filter_upwards [growth d (((N+k:ℕ):ℝ)*Real.log 2/a)] with n hn
  have hp : 0 < width n ^ d := by unfold width; positivity
  have h : N+width n^d*k ≤ (N+k)*width n^d := by
    rw [add_mul,mul_comm k]
    gcongr
    exact Nat.le_mul_of_pos_right _ hp
  have hr : ((N+k:ℕ):ℝ)*(width n:ℝ)^d * Real.log 2 < a*Real.sqrt n := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ ha] at hn
    linarith only [hn]
  calc
    _ ≤ b N * cost d n ^ k := mul_le_mul_of_nonneg_right hN (pow_nonneg (b_pos _).le _)
    _ = b (N+width n^d*k) := by rw [b_add,b_mul,cost]
    _ ≤ b ((N+k)*width n^d) := b_mono h
    _ = Real.exp (((N+k:ℕ):ℝ)*(width n:ℝ)^d * Real.log 2) := by
      rw [← Nat.cast_pow,← Nat.cast_mul,Real.exp_nat_mul,Real.exp_log (by norm_num)]
      rfl
    _ < _ := Real.exp_lt_exp.mpr hr

end
end ZilberPink.Schneider
