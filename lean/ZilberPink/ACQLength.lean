import ZilberPink.ACQElliptic

/-!
# Reading two component lengths from the elliptic tensor norm
-/

namespace ZilberPink.Coordinates.WeightEstimate

open Matrix HodgeSum DiskMetric

variable {r : ℕ} {a : Fin r → ℤ} {w : ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {B : Mat r} {z : ℂ}

theorem sq_smul (c : ℂ) (v : Vec r) : sq w a Q B (c • v) = ‖c‖^2 * sq w a Q B v := by
  unfold DiskMetric.sq MetricCompact.quadratic
  rw [star_smul,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc (star c),
    Complex.star_def,Complex.conj_mul']
  simp [← Complex.ofReal_pow]

theorem sq_sum (hB : Polarized w a Q B) (u v : Vec r) :
    sq w a Q B (u+v) ≤ 2 * (sq w a Q B u + sq w a Q B v) := by
  have he : sq w a Q B (u+v) + sq w a Q B (u-v) = 2 * (sq w a Q B u + sq w a Q B v) := by
    unfold DiskMetric.sq MetricCompact.quadratic
    simp only [star_add,star_sub,mulVec_add,mulVec_sub,dotProduct_add,add_dotProduct,sub_dotProduct,
      dotProduct_sub,Complex.add_re,Complex.sub_re]
    ring
  rw [← he]
  exact le_add_of_nonneg_right (sq_nonneg hB _)

theorem sq_left (hB : Polarized w a Q B) (hz : 0 < z.im) (v : Vec (r+r)) :
    sq w a Q B (left v) * z.im ≤ sq (w+1) (label a) (polar Q) (elliptic z B) v := by
  obtain ⟨x,y,rfl⟩ := exists_union hz v
  rw [elliptic_sq hB hz,unionVec,mix,left_append,one_smul]
  exact (mul_le_mul_of_nonneg_right (sq_sum hB x y) hz.le).trans_eq (by ring)

theorem sq_right (hB : Polarized w a Q B) (hz : 1 ≤ z.im) {K : ℝ} (hk : |z.re| ≤ K) (v : Vec (r+r)) :
    sq w a Q B (right v) ≤ (1+K^2) * z.im * sq (w+1) (label a) (polar Q) (elliptic z B) v := by
  have hp := zero_lt_one.trans_le hz
  obtain ⟨x,y,rfl⟩ := exists_union hp v
  have hn : ‖z‖^2 ≤ (1+K^2) * z.im^2 := by
    have hr := pow_le_pow_left₀ (abs_nonneg _) hk 2
    rw [sq_abs] at hr
    rw [Complex.sq_norm,Complex.normSq_apply]
    nlinarith only [hr,mul_le_mul_of_nonneg_left (one_le_pow₀ hz (n := 2)) (sq_nonneg K)]
  rw [elliptic_sq hB hp,unionVec,mix,right_append]
  refine (sq_sum hB _ _).trans ?_
  rw [sq_smul,sq_smul,norm_star,← mul_add]
  have hh := mul_le_mul_of_nonneg_right hn (add_nonneg (DiskMetric.sq_nonneg hB x) (DiskMetric.sq_nonneg hB y))
  nlinarith only [hh]

end ZilberPink.Coordinates.WeightEstimate
