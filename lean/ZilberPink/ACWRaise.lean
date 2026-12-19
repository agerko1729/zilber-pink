import ZilberPink.ACWSelf

/-!
# Conjugating the grading by the nilpotent flow

The adjoint of the logarithm raises weight by two.
A common upper triangular operator occurs in both
transformed Hodge gradings.
-/

namespace ZilberPink.Coordinates.SplitLimit

open Matrix WeightEstimate Set
open scoped ComplexOrder

noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {B N Y : Mat r}

theorem sharp_comm (hB : B.det ≠ 0) (U V : Mat r) :
    comm (sharp w a B U) (sharp w a B V) = -sharp w a B (comm U V) := by
  let L := torusOperator w a B (-Complex.I)
  let R := torusOperator w a B Complex.I
  have he : R*L = 1 := weil_cancel hB
  have hh (A T : Mat r) : sharp w a B A * sharp w a B T = L * (A*T) * R := by
    change -(L*A*R) * -(L*T*R) = _
    rw [neg_mul_neg,mul_assoc (L*A) R,← mul_assoc R,← mul_assoc R,he,one_mul]
    simp only [mul_assoc]
  rw [comm,hh,hh,sharp,comm,neg_neg,mul_sub,sub_mul]

def upperPart (w : ℤ) (a : Fin r → ℤ) (B N : Mat r) := grade w a B - Complex.I • N

variable (D : Chains N) (h : Relations w a Q B N D.Y)
include h

theorem Relations.raise : comm D.Y (sharp w a B N) = (2:ℂ) • sharp w a B N := by
  rw [← h.self D,sharp_comm h.pol.basis,comm,h.bracket]
  simp only [sharp,smul_mul_assoc,mul_smul_comm]
  module

theorem Relations.upper_comm : comm D.Y (upperPart w a B N) = (-2*Complex.I) • sharp w a B N := by
  have he : comm D.Y (upperPart w a B N) =
      -comm (grade w a B) D.Y - Complex.I • (D.Y*N-N*D.Y) := by
    simp only [comm,upperPart,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm]
    module
  rw [he,h.grade_y,h.bracket]
  module

theorem Relations.lower_comm : comm (grade w a B) N = -Complex.I • D.Y := by
  have he := h.grade_n
  rw [h.self D] at he
  have hp : (-Complex.I / 2) * (2*Complex.I) = 1 := by
    linear_combination -Complex.I_mul_I
  calc
    _ = (-Complex.I / 2) • ((2*Complex.I) • comm (grade w a B) N) := by rw [smul_smul,hp,one_smul]
    _ = _ := by rw [he]; module

end
end ZilberPink.Coordinates.SplitLimit
