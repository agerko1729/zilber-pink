import ZilberPink.ACWEntries

/-!
# Computing adjoints and commutators in the Hodge frame
-/

namespace ZilberPink.Coordinates.SplitLimit

open Matrix WeightEstimate Set
open scoped ComplexOrder

noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {B N Y : Mat r}

def comm (A T : Mat r) : Mat r := A*T - T*A

variable (hB : B.det ≠ 0) (A T : Mat r)

theorem entries_add : entries B (A+T) = entries B A + entries B T := by simp [entries,add_mul,mul_add]
theorem entries_smul (t : ℂ) : entries B (t • T) = t • entries B T := by simp [entries]
theorem entries_neg : entries B (-T) = -entries B T := by simp [entries]
theorem entries_sub : entries B (A-T) = entries B A - entries B T := by simp [entries,sub_mul,mul_sub]

include hB

theorem entries_mul : entries B (A*T) = entries B A * entries B T := by
  unfold entries
  rw [mul_assoc (B⁻¹ * A) B,← mul_assoc B,← mul_assoc B,B.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hB)]
  simp [mul_assoc]

theorem entries_conj : entries B (B*T*B⁻¹) = T := by
  unfold entries
  have hu := B.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hB)
  rw [← mul_assoc,← mul_assoc,hu,one_mul,mul_assoc,hu,mul_one]

theorem entries_injective : Function.Injective (entries B) := by
  have he (A : Mat r) : B * entries B A * B⁻¹ = A := by
    have hu := B.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hB)
    rw [entries,← mul_assoc,← mul_assoc,hu,one_mul,mul_assoc,hu,mul_one]
  exact fun A T h => by rw [← he A,← he T,h]

theorem entries_grade_comm (i j : Fin r) :
    entries B (comm (grade w a B) T) i j = (2*((a i:ℂ) - a j))*entries B T i j := by
  rw [comm,entries_sub,entries_mul hB,entries_mul hB,grade,entries_conj hB,Matrix.sub_apply,diagonal_mul,mul_diagonal]
  push_cast
  ring

def factor (w p : ℤ) := Complex.I ^ p * star Complex.I ^ (w-p)

omit hB in
theorem factor_ne (w p : ℤ) : factor w p ≠ 0 := by
  exact mul_ne_zero (zpow_ne_zero _ Complex.I_ne_zero) (zpow_ne_zero _ (by simp))

omit hB in
theorem factor_succ (w p : ℤ) : factor w (p+1) = -factor w p := by
  simp only [factor,Complex.star_def,Complex.conj_I,sub_add_eq_sub_sub,zpow_add₀ Complex.I_ne_zero,
    zpow_sub₀ (neg_ne_zero.mpr Complex.I_ne_zero),zpow_one]
  field_simp

theorem entries_sharp (i j : Fin r) :
    factor w (a i) * entries B (sharp w a B T) i j = - (entries B T i j * factor w (a j)) := by
  let C := torusOperator w a B Complex.I
  have he : C * sharp w a B T = -(T * C) := by
    unfold C sharp
    rw [mul_neg,← mul_assoc,← mul_assoc,weil_cancel hB,one_mul]
  have hc : entries B C = diagonal (fun j => factor w (a j)) := entries_conj hB _
  have hh := congrArg (fun X => entries B X i j) he
  simpa only [entries_mul hB,entries_neg,hc,diagonal_mul,mul_diagonal,Matrix.neg_apply] using hh

end
end ZilberPink.Coordinates.SplitLimit
