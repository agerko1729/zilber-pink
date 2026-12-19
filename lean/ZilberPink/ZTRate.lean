import ZilberPink.ZMBound

/-!
# Exponential rate from iteration of a negative power
-/

namespace ZilberPink.Coordinates.FixedPart

theorem exponential_of_potential {e c b t : ℝ} (he : 0 < e) (hc : 0 < c) (hb : 0 < b)
    (ht : 0 < t) {m : ℕ} (h : boundedPower e t ≤ -(b^m * c)) :
    t ≤ c^(-e⁻¹) * (b^(-e⁻¹))^m := by
  rw [boundedPower, neg_le_neg_iff] at h
  calc
    t = (t^(-e))^(-e⁻¹) := by rw [← Real.rpow_mul ht.le, neg_mul_neg, mul_inv_cancel₀ he.ne', Real.rpow_one]
    _ ≤ (b^m * c)^(-e⁻¹) := Real.rpow_le_rpow_of_nonpos (mul_pos (pow_pos hb m) hc) h
      (neg_nonpos.mpr (inv_nonneg.mpr he.le))
    _ = _ := by
      rw [Real.mul_rpow (pow_nonneg hb.le m) hc.le, mul_comm, ← Real.rpow_natCast, ← Real.rpow_mul hb.le,
        mul_comm (m : ℝ), Real.rpow_mul hb.le, Real.rpow_natCast]

end ZilberPink.Coordinates.FixedPart
