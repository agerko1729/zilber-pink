import ZilberPink.YXInterval
import ZilberPink.YXRotate
import Mathlib.Tactic.FieldSimp

/-!
# Linear dependence on logarithmic separation and size
-/

namespace ZilberPink.Energy.Cut

noncomputable def gapScale (q : ℕ) (t : ℝ) := margin q (Real.exp (-t))

noncomputable def sizeScale (q : ℕ) (t : ℝ) := Real.exp t + gapScale q t

theorem gapScale_pos (q : ℕ) (t : ℝ) : 0 < gapScale q t := margin_pos q (Real.exp_pos _)

theorem sizeScale_pos (q : ℕ) (t : ℝ) : 0 < sizeScale q t := add_pos (Real.exp_pos _) (gapScale_pos q t)

theorem scale_ratio (q : ℕ) (t : ℝ) :
    (gapScale q t + 2 * sizeScale q t) / gapScale q t =
      3 + 64 * ((q : ℝ) + 2) ^ 2 * Real.exp t ^ 2 := by
  have hq : (q : ℝ) + 2 ≠ 0 := by positivity
  simp only [sizeScale, gapScale, margin, Real.exp_neg]
  field_simp
  ring

theorem log_ratio (q : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Real.log ((gapScale q t + 2 * sizeScale q t) / gapScale q t) ≤
      300 + 2 * (Real.log ((q : ℝ) + 1) + t) := by
  let y := (q : ℝ) + 1
  let x := Real.exp t
  have hy : 1 ≤ y := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hx : 1 ≤ x := by unfold x; rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr ht
  have hxy : 1 ≤ y ^ 2 * x ^ 2 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hy) (one_le_pow₀ hx)
  have hz : (q : ℝ) + 2 ≤ 2 * y := by unfold y; linarith only [Nat.cast_nonneg (α := ℝ) q]
  have he : 3 + 64 * ((q : ℝ) + 2) ^ 2 * x ^ 2 ≤ 300 * y ^ 2 * x ^ 2 := calc
    _ ≤ 3 + 64 * (2 * y) ^ 2 * x ^ 2 := by gcongr
    _ ≤ _ := by linarith only [hxy]
  have hp : 0 < 3 + 64 * ((q : ℝ) + 2) ^ 2 * x ^ 2 := by positivity
  have h := Real.log_le_log hp he
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, show Real.log x = t from Real.log_exp t] at h
  rw [scale_ratio]
  change Real.log (3 + 64 * ((q : ℝ) + 2) ^ 2 * x ^ 2) ≤ 300 + 2 * (Real.log y + t)
  have h₃ := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 300)
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h, h₃]

theorem count_le (q : ℕ) (hq : 0 < q) {t : ℝ} (ht : 0 ≤ t) :
    segmentCount q (sizeScale q t) (gapScale q t) ≤ 600000 * q * (1 + t + Real.log (q + 1)) := by
  have hy : 0 ≤ Real.log ((q : ℝ) + 1) := Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hk : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  have hz := mul_le_mul_of_nonneg_left (log_ratio q ht) (by positivity : 0 ≤ (q : ℝ))
  unfold segmentCount
  linarith only [hk, hz, mul_nonneg (Nat.cast_nonneg (α := ℝ) q) ht,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) q) hy]

end ZilberPink.Energy.Cut
