import ZilberPink.NFPower

/-!
# Polynomial growth from a lower comparison

A reciprocal-power bound on the negative potential
implies polynomial growth of the original quantity
at integral multiples of any fixed real period.
-/

namespace ZilberPink.Coordinates.FixedPart

theorem polynomial_of_potential {e c : ℝ} (he : 0 < e) (hc : 0 < c) (s : ℝ) :
    ∃ (C : ℝ) (N : ℕ), ∀ (n : ℕ) (u : ℝ), 0 < u →
      boundedPower e u ≤ -(c / (1+|(n : ℝ)*s|)^2) → u ≤ C * (1+(n : ℝ))^N := by
  let A := (1+|s|)^2 / c
  have hA : 0 ≤ A := div_nonneg (sq_nonneg _) hc.le
  obtain ⟨N,hN⟩ := exists_nat_ge (2 * e⁻¹)
  refine ⟨A^e⁻¹,N,fun n u hu h => ?_⟩
  let x := 1 + (n : ℝ)
  have hx : 1 ≤ x := le_add_of_nonneg_right (Nat.cast_nonneg n)
  have hy : 0 < 1 + |(n : ℝ)*s| := by positivity
  have hp : 0 < u^e := Real.rpow_pos_of_pos hu _
  have hh : u^e ≤ (1 + |(n : ℝ)*s|)^2 / c := by
    rw [boundedPower,neg_le_neg_iff,Real.rpow_neg hu.le,← one_div] at h
    have ht := (div_le_div_iff₀ (sq_pos_of_pos hy) hp).mp h
    exact (le_div_iff₀ hc).mpr (by linarith only [ht])
  have hb : 1 + |(n : ℝ)*s| ≤ (1+|s|)*x := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg n)]
    dsimp only [x]
    nlinarith only [abs_nonneg s,Nat.cast_nonneg (α := ℝ) n]
  have hr : u^e ≤ A * x^2 := by
    refine hh.trans ?_
    have hh := div_le_div_of_nonneg_right (pow_le_pow_left₀ hy.le hb 2) hc.le
    simpa only [mul_pow,A,div_mul_eq_mul_div] using hh
  calc
    u = (u^e)^e⁻¹ := by rw [← Real.rpow_mul hu.le,mul_inv_cancel₀ he.ne',Real.rpow_one]
    _ ≤ (A*x^2)^e⁻¹ := Real.rpow_le_rpow hp.le hr (inv_nonneg.mpr he.le)
    _ = A^e⁻¹ * x^(2*e⁻¹) := by
      rw [Real.mul_rpow hA (sq_nonneg x),Real.rpow_mul (zero_le_one.trans hx),Real.rpow_two]
    _ ≤ A^e⁻¹ * x^N := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hA _)
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hx hN

end ZilberPink.Coordinates.FixedPart
