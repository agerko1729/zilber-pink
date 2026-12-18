import ZilberPink.Marking
import ZilberPink.PointGroup

/-! # The individual Hodge torus operators in a fixed marking -/

namespace ZilberPink.Coordinates

variable {r : ℕ}

/-- The matrix of the torus action on the splitting columns. -/
noncomputable def torusOperator (w : ℤ) (a : Fin r → ℤ) (B : Mat r) (z : ℂ) : Mat r :=
  B * Matrix.diagonal (fun j => z ^ a j * (star z) ^ (w - a j)) * B⁻¹

theorem torusOperator_iff (w : ℤ) (a : Fin r → ℤ) (B : Mat r) (hB : B.det ≠ 0)
    (z : ℂ) (g : Mat r) :
    g = torusOperator w a B z ↔
      ∀ i j, (g * B) i j = B i j * z ^ a j * (star z) ^ (w - a j) := by
  let A := Matrix.diagonal (fun j => z ^ a j * (star z) ^ (w - a j))
  have hu := isUnit_iff_ne_zero.mpr hB
  change g = B * A * B⁻¹ ↔ _
  constructor
  · rintro rfl i j
    rw [Matrix.mul_assoc, B.nonsing_inv_mul hu, Matrix.mul_one]
    simp only [A, Matrix.mul_diagonal, mul_assoc]
  · intro h
    have hg : g * B = B * A := by
      ext i j
      simp only [h, A, Matrix.mul_diagonal, mul_assoc]
    rw [← hg, Matrix.mul_assoc, B.mul_nonsing_inv hu, Matrix.mul_one]

theorem torusOperator_mem (w : ℤ) (a : Fin r → ℤ) (B : Mat r) (hB : B.det ≠ 0)
    {z : ℂ} (hz : z ≠ 0) : torusOperator w a B z ∈ hodgeTorus w a B :=
  ⟨z, hz, (torusOperator_iff w a B hB z _).mp rfl⟩

theorem hodgeTorus_eq_range (w : ℤ) (a : Fin r → ℤ) (B : Mat r) (hB : B.det ≠ 0) :
    hodgeTorus w a B = Set.range (fun z : {z : ℂ // z ≠ 0} => torusOperator w a B z) := by
  ext g
  constructor
  · rintro ⟨z, hz, hg⟩
    exact ⟨⟨z, hz⟩, ((torusOperator_iff w a B hB z g).mpr hg).symm⟩
  · rintro ⟨z, rfl⟩
    exact torusOperator_mem w a B hB z.property

/-- Basis independence for a fixed torus parameter. -/
theorem torusOperator_eq_of_pieces_eq (w : ℤ) (a b : Fin r → ℤ) (B C : Mat r)
    (hB : B.det ≠ 0) (hC : C.det ≠ 0) (hp : ∀ p, piece a B p = piece b C p) (z : ℂ) :
    torusOperator w a B z = torusOperator w b C z := by
  let s : ℤ → ℂ := fun p => z ^ p * (star z) ^ (w - p)
  have h := (torusOperator_iff w a B hB z _).mp rfl
  apply (torusOperator_iff w b C hC z _).mpr
  simp only [mul_assoc] at h ⊢
  exact (column_action_iff b C _ s).mpr (fun p v hv =>
    (column_action_iff a B _ s).mp h p v ((hp p).symm ▸ hv))

end ZilberPink.Coordinates
