import ZilberPink.ScottMatrices
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Trace contraction by a matrix of rank at most one
-/

namespace ZilberPink.Reflection

open Scott
noncomputable section

variable {K : Type} [Field K] {r : ℕ}
local notation "W" => Mat K r

def Contracts (R : W) : Prop := ∀ X : W, R*X*R = (X*R).trace • R

theorem Contracts.left {R : W} (h : Contracts R) (Y : W) : Contracts (Y*R) := by
  intro X
  rw [show Y*R*X*(Y*R) = Y*(R*(X*Y)*R) by simp [mul_assoc],h,mul_smul_comm,mul_assoc]

theorem Contracts.right {R : W} (h : Contracts R) (Y : W) : Contracts (R*Y) := by
  intro X
  rw [show R*Y*X*(R*Y) = R*(Y*X)*R*Y by simp [mul_assoc],h,smul_mul_assoc,
    mul_assoc,Matrix.trace_mul_comm Y,mul_assoc]

theorem contracts_of_minors {R : W} (h : ∀ i j k l, R i j * R k l = R i l * R k j) : Contracts R := by
  intro X
  ext i l
  simp only [Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,Matrix.trace,Matrix.diag_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm (R i j),mul_assoc,h,mul_comm (R i l),mul_assoc]

theorem minors_of_rank {R : W} (h : R.rank ≤ 1) (i j k l : Fin r) :
    R i j * R k l = R i l * R k j := by
  let M := R.submatrix ![i,k] ![j,l]
  have ht : M.rank ≤ 1 := (Matrix.rank_submatrix_le R _ _).trans h
  have he : M.det = 0 := by
    by_contra hn
    rw [Matrix.rank_of_isUnit M ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hn)),
      Fintype.card_fin] at ht
    omega
  rw [Matrix.det_fin_two,sub_eq_zero] at he
  exact he

theorem contracts_of_rank {R : W} (h : R.rank ≤ 1) : Contracts R :=
  contracts_of_minors (minors_of_rank h)

end
end ZilberPink.Reflection
