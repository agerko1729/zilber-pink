import ZilberPink.StringGrowthUpper
import ZilberPink.ACQEstimate

/-! # Boundary estimates on a shortened string -/

namespace ZilberPink.Coordinates.WeightEstimate

open Matrix HodgeSum DiskMetric

variable {r : ℕ} {a : Fin r → ℤ} {w : ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
  {B A : Mat r} {z : ℂ} {K L : ℝ} {l j : ℕ} {v : Vec r}

theorem boundary_shorten (hB : Polarized w a Q B) (hz : 1 ≤ z.im) (hk : |z.re| ≤ K) (hj : j ≤ l)
    (hb : ∀ i ≤ l+1, sq w a Q B (diff A i v) ≤ L*z.im^((↑(l+1):ℤ)-2*i)) :
    sq (w+1) (label a) (polar Q) (elliptic z B) (diff (liftShift A) j (shorten A (l+1) v)) ≤
      (2*(4*((l:ℝ)+1)^2 + (1+K^2))) * L * z.im^((l:ℤ)-2*j) := by
  have hp := zero_lt_one.trans_le hz
  let U := L*z.im^((↑(l+1):ℤ)-2*j)
  have h₁ : sq w a Q B (diff A j v) ≤ U := hb j (by omega)
  have h₂ : z.im^2 * sq w a Q B (diff A (j+1) v) ≤ U := by
    refine (mul_le_mul_of_nonneg_left (hb (j+1) (by omega)) (by positivity)).trans_eq ?_
    unfold U
    rw [show (↑(l+1):ℤ)-2*j = 2+((↑(l+1):ℤ)-2*(↑(j+1):ℤ)) by omega,zpow_add₀ hp.ne',zpow_two]
    ring
  have h₃ := (le_mul_of_one_le_left (DiskMetric.sq_nonneg hB _) (one_le_pow₀ hz (n := 2))).trans h₂
  have h₄ : sq w a Q B (A.mulVec (diff A j v)) ≤ 4*U := by
    have hh := sq_sum hB (diff A (j+1) v) (diff A j v)
    have he : diff A (j+1) v + diff A j v = A.mulVec (diff A j v) := by rw [diff_succ,sub_add_cancel]
    rw [he] at hh
    linarith only [hh,h₁,h₃]
  have h₅ : ‖(j:ℂ) - ↑(l+1)‖ ≤ (l:ℝ)+1 := by
    rw [norm_sub_rev,← Nat.cast_sub (show j ≤ l+1 by omega),Complex.norm_natCast]
    exact_mod_cast Nat.sub_le (l+1) j
  let u := diff (liftShift A) j (shorten A (l+1) v)
  have hl : z.im^2*sq w a Q B (left u) ≤ U := by simpa only [u,diff_shorten,left_append] using h₂
  have hr : sq w a Q B (right u) ≤ ((l:ℝ)+1)^2 * (4*U) := by
    rw [show u = _ from diff_shorten ..,right_append,sq_smul]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h₅ 2) h₄ (DiskMetric.sq_nonneg hB _) (by positivity)
  have hh := elliptic_bound hB hz hk u
  have hh' : z.im * sq (w+1) (label a) (polar Q) (elliptic z B) u ≤ 2*(4*((l:ℝ)+1)^2 + (1+K^2))*U := by
    nlinarith only [hh,hr,mul_le_mul_of_nonneg_left hl (show 0 ≤ 1+K^2 by positivity)]
  refine le_of_mul_le_mul_left (hh'.trans_eq ?_) hp
  unfold U
  rw [show (↑(l+1):ℤ)-2*j = ((l:ℤ)-2*j)+1 by omega,zpow_add_one₀ hp.ne']
  ring

end ZilberPink.Coordinates.WeightEstimate
