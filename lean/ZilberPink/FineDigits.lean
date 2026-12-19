import ZilberPink.FineScale

/-!
# Dyadic resolution of the fine polydisk
-/

namespace ZilberPink.Precision

open Filter
open scoped Topology
noncomputable section

variable {l : Filter ℕ} {u : ℕ → ℕ} {g κ : ℝ}


def fineBits (k : ℝ) : ℕ := ⌈(2 / Real.log 2) * k * Real.log k⌉₊

theorem fineBits_accuracy : ∀ᶠ k : ℝ in atTop, 2/(2:ℝ)^fineBits k < Real.exp (-k * Real.log k) ∧
    Real.exp k + 1 ≤ (2:ℝ)^fineBits k := by
  filter_upwards [eventually_ge_atTop (2:ℝ),Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with k hk hl
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h : 2*k*Real.log k ≤ (fineBits k:ℝ)*Real.log 2 := by
    apply (div_le_iff₀ hp).mp
    unfold fineBits
    rw [show 2*k*Real.log k / Real.log 2 = (2/Real.log 2)*k*Real.log k by ring]
    exact Nat.le_ceil _
  let t := k*Real.log k
  have ht : k ≤ t := le_mul_of_one_le_right (by linarith) hl
  have he : 2 < Real.exp t := by linarith [Real.add_one_le_exp t]
  have hb : Real.exp t * Real.exp t ≤ (2:ℝ)^fineBits k := by
    rw [← Real.exp_add,← Real.exp_log (by norm_num : (0:ℝ)<2),← Real.exp_nat_mul,Real.exp_le_exp]
    linarith
  constructor
  · rw [neg_mul,Real.exp_neg,← one_div,div_lt_div_iff₀ (by positivity) (Real.exp_pos _),one_mul]
    exact (mul_lt_mul_of_pos_right he (Real.exp_pos _)).trans_le hb
  exact (show Real.exp k + 1 ≤ Real.exp t * Real.exp t by nlinarith [Real.exp_le_exp.mpr ht]).trans hb

theorem fineBits_cost {ε : ℝ} (hε : 0 < ε) : ∀ᶠ k : ℝ in atTop, 3*(fineBits k:ℝ)+2 ≤ k^(1+ε) := by
  let D := 2 / Real.log 2
  have hd : 0 < D := by unfold D; positivity
  have hD : 0 < 3*D+5 := by positivity
  have hl := (isLittleO_log_rpow_atTop hε).tendsto_div_nhds_zero.eventually
    (gt_mem_nhds (show (0:ℝ) < 1/(3*D+5) by positivity))
  filter_upwards [hl,eventually_ge_atTop (1:ℝ),Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with k h hk he
  have hp : 0 < k := zero_lt_one.trans_le hk
  have h₁ := (div_lt_div_iff₀ (Real.rpow_pos_of_pos hp ε) hD).mp h
  have h₂ : (fineBits k:ℝ) < D*k*Real.log k + 1 := Nat.ceil_lt_add_one (by positivity)
  have h₃ := one_le_mul_of_one_le_of_one_le hk he
  rw [Real.rpow_add hp,Real.rpow_one]
  linarith only [h₂,h₃,mul_le_mul_of_nonneg_left h₁.le hp.le]

theorem subpower_fineScale {b : ℕ → ℕ} (hu : Tendsto u l atTop) (hκ : 0 < κ) (hb : Subpower l b u)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ a in l, (b a:ℝ) ≤ (fineScale u κ a)^ε := by
  filter_upwards [(subpower_iff_rpow hu).mp hb _ (mul_pos hκ hε)] with a ha
  rwa [fineScale,← Real.rpow_mul (Nat.cast_nonneg _)]

end
end ZilberPink.Precision
