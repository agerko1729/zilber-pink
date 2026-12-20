import ZilberPink.MeridianLimitTransport
import ZilberPink.HiggsScalarLogarithm

/-! A conjugate of a matrix over the algebraic numbers has a locally inner logarithmic derivative. -/

namespace ZilberPink.GroupRigidity

open Set Filter Function Matrix Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

open Fuchsian.Physical
variable {A B : Mat r} (δ : ArithmeticDerivation)

theorem rank_le (h : Similar A B) : (A-1).rank ≤ (B-1).rank := by
  obtain ⟨T,ht,he⟩ := h
  have hT : A-1 = T⁻¹ * (B-1) * T := by
    rw [mul_assoc,sub_mul,one_mul,he,mul_sub,←mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ht),one_mul]
  rw [hT]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

theorem rank_eq (h : Similar A B) : (A-1).rank = (B-1).rank := le_antisymm (rank_le h) (rank_le h.symm)

theorem local_coboundary (h : Similar A B) (hd : B.det ≠ 0) (ha : ∀ i j, IsAlgebraic ℚ (B i j)) :
    ∃ X, δ.logMatrix A = X - A * X * A⁻¹ := by
  obtain ⟨T,ht,he⟩ := h.symm
  have hB : δ.mat B = 0 := Matrix.ext fun i j => δ.kills (ha i j)
  have h₀ : δ.logMatrix B = 0 := by rw [ArithmeticDerivation.logMatrix,hB,zero_mul]
  have hh := congrArg δ.logMatrix he
  rw [δ.logMatrix_mul ht,δ.logMatrix_mul hd,h₀,mul_zero,zero_mul,add_zero] at hh
  exact ⟨δ.logMatrix T,eq_sub_iff_add_eq.mpr hh⟩

theorem trace_killed (hd : A.det ≠ 0) (h : δ.logMatrix A = B - A * B * A⁻¹) : δ A.trace = 0 := by
  have he := congrArg (· * A) h
  simp only [ArithmeticDerivation.logMatrix,sub_mul,mul_assoc,A.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hd),mul_one] at he
  change δ (∑ i, A i i) = 0
  rw [map_sum]
  change (δ.mat A).trace = 0
  rw [he,Matrix.trace_sub,Matrix.trace_mul_comm,sub_self]

end
end ZilberPink.GroupRigidity
