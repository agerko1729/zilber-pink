import ZilberPink.CMClassPoints
import ZilberPink.LegendreDeltaNome
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Numerical bounds for the principal nome
-/

namespace ZilberPink.Legendre.Delta

open CM
noncomputable section

theorem norm_nome_principal (m : ℕ) :
    ‖nome (principal m)‖ = (Real.exp (Real.pi * Real.sqrt m / 2))⁻¹ := by
  rw [nome,Complex.norm_exp,← Real.exp_neg]
  congr 1
  simp [principal,Complex.mul_re,Complex.mul_im]
  ring

private theorem exp_lower (x : ℝ) (hx : 0 ≤ x) :
    ∑ i ∈ Finset.range 12, x^i / (Nat.factorial i : ℝ) ≤ Real.exp x :=
  Real.sum_le_exp_of_nonneg hx 12

theorem norm_nome_seven {m : ℕ} (hm : 7 ≤ m) : ‖nome (principal m)‖ ≤ 1/62 := by
  have hs : (264:ℝ)/100 ≤ Real.sqrt m := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
    exact le_trans (by norm_num) (show (7:ℝ) ≤ m by exact_mod_cast hm)
  have he : 62 ≤ Real.exp (414/100) :=
    le_trans (by norm_num [Finset.sum_range_succ,Nat.factorial]) (exp_lower _ (by norm_num))
  have hh : (414:ℝ)/100 ≤ Real.pi * Real.sqrt m / 2 := by
    linarith only [mul_le_mul Real.pi_gt_d2.le hs (by norm_num) Real.pi_pos.le]
  rw [norm_nome_principal,one_div]
  exact inv_anti₀ (by norm_num) (he.trans (Real.exp_le_exp.mpr hh))

theorem norm_nome_eight {m : ℕ} (hm : 8 ≤ m) :
    ‖nome (principal m)‖ * Real.sqrt m ≤ 1/28 := by
  have hs : (282:ℝ)/100 ≤ Real.sqrt m := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
    exact le_trans (by norm_num) (show (8:ℝ) ≤ m by exact_mod_cast hm)
  have he : 80 ≤ Real.exp (44/10) :=
    le_trans (by norm_num [Finset.sum_range_succ,Nat.factorial]) (exp_lower _ (by norm_num))
  have ht : 28 * Real.sqrt m ≤ Real.exp (Real.pi * Real.sqrt m / 2) := by
    let t := Real.pi * Real.sqrt m / 2 - 44/10
    have hu := (mul_le_mul_of_nonneg_left (Real.add_one_le_exp t) (by norm_num : (0:ℝ) ≤ 80)).trans
      (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le)
    rw [← Real.exp_add,show 44/10+t = Real.pi * Real.sqrt m / 2 by unfold t; ring] at hu
    unfold t at hu
    linarith only [hs,hu,mul_le_mul_of_nonneg_right Real.pi_gt_d2.le (Real.sqrt_nonneg (m:ℝ))]
  rw [norm_nome_principal,mul_comm,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  linarith only [ht]

end
end ZilberPink.Legendre.Delta
