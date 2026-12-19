import ZilberPink.StepFrameColumns

/-!
# Projector and determinant of the frame on opposite filtration steps
-/

namespace ZilberPink.Coordinates.JointCusp.StepFrame

open Function Set Filter
open scoped Topology
noncomputable section

open Matrix SplitAnalytic
variable {r : ℕ} {w : ℤ} (a : Fin r → ℤ) (τ : Equiv.Perm (Fin r)) (p : ℤ) (L : Mat r)

def select := diagonal fun j => above p (a j)

variable (B : Mat r) (hτ : ∀ i, a (τ i) = w - a i) (hb : B.det ≠ 0)
    (hL : ∀ q, step a B q = step a L q)
    (hc : ∀ j, star (B.col j) ∈ step a L (w - a j))
include hτ hb hL hc

theorem determinant_projector :
    (matrix a τ p L).det ≠ 0 ∧ projector a B p = projector a (matrix a τ p L) p := by
  let M := matrix a τ p L
  have hh (j : Fin r) : ∃ u : Vec r, M.mulVec u = B.col j ∧
      ∀ i, above p (a i) * u i = u i * above p (a j) := by
    by_cases hj : p ≤ a j
    · have hi : B.col j ∈ step a L p := by
        rw [← hL]
        exact piece_le_step hj (column_in_piece a B j)
      obtain ⟨u,hu,h⟩ := upper a τ p L hi
      exact ⟨u,hu,by simpa [above,hj] using h⟩
    obtain ⟨u,hu,h⟩ := hc j
    have hi : star (B.col j) ∈ step a L (w+1-p) := by
      refine ⟨u,fun i hi => hu i ?_,h⟩
      change ¬ w+1-p ≤ a i at hi
      change ¬ w-a j ≤ a i
      omega
    obtain ⟨v,hv,h'⟩ := lower a τ p L hτ hi
    exact ⟨v,hv,by simpa [above,hj] using h'⟩
  choose u hu h using hh
  let U : Mat r := fun i j => u j i
  have he : M * U = B := Matrix.ext fun i j => congrFun (hu j) i
  have hU : select a p * U = U * select a p := by
    ext i j
    simpa only [select,diagonal_mul,mul_diagonal] using h j i
  have hd : M.det ≠ 0 := by rw [← he,det_mul] at hb; exact left_ne_zero_of_mul hb
  refine ⟨hd,?_⟩
  change B * select a p * B⁻¹ = M * select a p * M⁻¹
  have hb' := mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hb)
  have hu' : M⁻¹ * B = U := by rw [← he,← mul_assoc,nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hd),one_mul]
  have hh' : M * select a p * M⁻¹ * B = B * select a p := by rw [mul_assoc,hu',mul_assoc,hU,← mul_assoc,he]
  rw [← hh',mul_assoc,hb',mul_one]
end
end ZilberPink.Coordinates.JointCusp.StepFrame
