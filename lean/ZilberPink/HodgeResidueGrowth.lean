import ZilberPink.HodgeResidueExponential

/-! A logarithmic frame and its inverse have at most power growth on every sector. -/

namespace ZilberPink.Coordinates.HodgeMinors.Residue

open Matrix NormedSpace
open scoped Matrix.Norms.Frobenius

variable {d : ℕ}

private theorem tower (L : Mat d) (z : ℂ) (n : ℕ) :
    ‖phase L (z + (n:ℂ)*Complex.I)‖ ≤ ‖phase L z‖ * ‖phase L Complex.I‖^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,phase_add,pow_succ,← mul_assoc]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg _))

private theorem split_height {z : ℂ} (hz : 0 ≤ z.im) :
    ∃ (w : ℂ) (n : ℕ), ‖w‖ ≤ |z.re| + 1 ∧ (n:ℝ) ≤ z.im ∧ z = w + (n:ℂ)*Complex.I := by
  let n := ⌊z.im⌋₊
  have hn : (n:ℝ) ≤ z.im := Nat.floor_le hz
  let w := z - (n:ℂ)*Complex.I
  refine ⟨w,n,?_,hn,(sub_add_cancel ..).symm⟩
  have hh := Complex.norm_le_abs_re_add_abs_im w
  rw [show w.re = z.re by simp [w],show w.im = z.im - (n:ℝ) by simp [w],
    abs_of_nonneg (sub_nonneg.mpr hn)] at hh
  linarith only [hh,show z.im < (n:ℝ)+1 from Nat.lt_floor_add_one _]

private theorem weight_le_one {z : ℂ} {n N : ℕ} (hn : (n:ℝ) ≤ z.im) :
    ‖Complex.exp (turn * z)‖^N * Real.exp (N:ℝ)^n ≤ 1 := by
  rw [Complex.norm_exp,← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_one_iff,
    show (turn*z).re = -(2*Real.pi*z.im) by simp [turn,Complex.mul_re,Complex.mul_im]]
  have hp : z.im ≤ 2*Real.pi*z.im := le_mul_of_one_le_left ((Nat.cast_nonneg _).trans hn)
    (by linarith only [Real.pi_gt_three])
  linarith only [mul_le_mul_of_nonneg_left (hn.trans hp) (Nat.cast_nonneg N : (0:ℝ) ≤ N)]

private theorem phase_sector_aux (L : Mat d) (R : ℝ) {N : ℕ} (hN : ‖phase L Complex.I‖ ≤ (N:ℝ)) :
    ∃ C : ℝ, ∀ z : ℂ, |z.re| ≤ R → 0 ≤ z.im → ‖Complex.exp (turn * z)‖^N * ‖phase L z‖ ≤ C := by
  have hc : Continuous (phase L) := continuous_iff_continuousAt.mpr fun t =>
    (hasDerivAt_exp_smul_const L t).continuousAt
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:ℂ) (R+1)).bddAbove_image hc.norm.continuousOn
  refine ⟨C,fun z hr hz => ?_⟩
  obtain ⟨w,n,hw,hn,he⟩ := split_height hz
  have hb : ‖phase L w‖ ≤ C := hC ⟨w,mem_closedBall_zero_iff.mpr (hw.trans (add_le_add hr le_rfl)),rfl⟩
  have hu : ‖phase L Complex.I‖ ≤ Real.exp (N:ℝ) :=
    hN.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  have ht : ‖phase L z‖ ≤ ‖phase L w‖ * Real.exp (N:ℝ)^n := by
    rw [he]
    exact (tower L w n).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu n) (norm_nonneg _))
  calc
    _ ≤ ‖Complex.exp (turn * z)‖^N * (‖phase L w‖ * Real.exp (N:ℝ)^n) :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    _ = (‖Complex.exp (turn * z)‖^N * Real.exp (N:ℝ)^n) * ‖phase L w‖ := by ring
    _ ≤ ‖phase L w‖ := mul_le_of_le_one_left (norm_nonneg _) (weight_le_one hn)
    _ ≤ _ := hb

theorem phase_sector (L : Mat d) :
    ∃ N : ℕ, ∀ R : ℝ, ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, |z.re| ≤ R → 0 ≤ z.im →
      ‖Complex.exp (turn * z)‖^N * (‖phase L z‖ + ‖(phase L z)⁻¹‖) ≤ C := by
  obtain ⟨N,hN⟩ := exists_nat_gt (max ‖phase L Complex.I‖ ‖phase (-L) Complex.I‖)
  refine ⟨N,fun R => ?_⟩
  obtain ⟨C,hC⟩ := phase_sector_aux L R ((le_max_left _ _).trans hN.le)
  obtain ⟨D,hD⟩ := phase_sector_aux (-L) R ((le_max_right _ _).trans hN.le)
  refine ⟨max 1 (C+D),lt_of_lt_of_le zero_lt_one (le_max_left _ _),fun z hr hz => ?_⟩
  have he : (phase L z)⁻¹ = phase (-L) z := by
    rw [Matrix.inv_eq_left_inv (phase_neg_mul L z)]
    simp [phase]
  rw [he,mul_add]
  exact (add_le_add (hC z hr hz) (hD z hr hz)).trans (le_max_right _ _)

end ZilberPink.Coordinates.HodgeMinors.Residue
