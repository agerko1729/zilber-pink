import ZilberPink.ACQLength

/-! # An upper estimate for an elliptic tensor from its component norms -/

namespace ZilberPink.Coordinates.WeightEstimate

open Matrix HodgeSum DiskMetric

variable {r : ℕ} {a : Fin r → ℤ} {w : ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {B : Mat r} {z : ℂ}

private theorem subNorm (hB : Polarized w a Q B) (z : ℂ) (u v : Vec r) :
    sq w a Q B (u-z•v) ≤ 2*(sq w a Q B u + ‖z‖^2 * sq w a Q B v) := by
  have h := sq_sum hB u ((-z) • v)
  rwa [sq_smul,norm_neg,neg_smul,← sub_eq_add_neg] at h

theorem elliptic_bound (hB : Polarized w a Q B) (hz : 1 ≤ z.im) {K : ℝ} (hk : |z.re| ≤ K) (v : Vec (r+r)) :
    z.im * sq (w+1) (label a) (polar Q) (elliptic z B) v ≤
      2 * (sq w a Q B (right v) + (1+K^2) * z.im^2 * sq w a Q B (left v)) := by
  have hp := zero_lt_one.trans_le hz
  have hn : ‖z‖^2 ≤ (1+K^2) * z.im^2 := by
    have hr := pow_le_pow_left₀ (abs_nonneg _) hk 2
    rw [sq_abs] at hr
    rw [Complex.sq_norm,Complex.normSq_apply]
    nlinarith only [hr,mul_le_mul_of_nonneg_left (one_le_pow₀ hz (n := 2)) (sq_nonneg K)]
  have he : ‖z - star z‖^2 = 4*z.im^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp
    ring
  obtain ⟨x,y,hv⟩ := exists_union hp v
  have hx : right v - star z • left v = (z-star z) • x := by
    rw [← hv,unionVec,mix,right_append,left_append,one_smul]
    module
  have hy : right v - z • left v = (star z-z) • y := by
    rw [← hv,unionVec,mix,right_append,left_append,one_smul]
    module
  have ht := subNorm hB (star z) (right v) (left v)
  have hu := subNorm hB z (right v) (left v)
  rw [hx,sq_smul,he,norm_star] at ht
  rw [hy,sq_smul,norm_sub_rev,he] at hu
  have hh := mul_le_mul_of_nonneg_right hn (DiskMetric.sq_nonneg hB (left v))
  nth_rw 1 [← hv]
  rw [elliptic_sq hB hp]
  nlinarith only [ht,hu,hh]

end ZilberPink.Coordinates.WeightEstimate
