import ZilberPink.TowerProfileSort
import ZilberPink.RayDegreeSize
import ZilberPink.ACHTestBound

/-!
# Existence of complementary labels and nonempty faces
-/

namespace ZilberPink.Coordinates.JointCusp.StepFrame

open Function Set Filter
open scoped Topology
noncomputable section

open Matrix SplitAnalytic
variable {r : ℕ} {w : ℤ} (a : Fin r → ℤ) (τ : Equiv.Perm (Fin r)) (p : ℤ) (L : Mat r)

open HodgeMinors Tower
variable {Q : Matrix (Fin r) (Fin r) ℚ} {B : Mat r}

theorem complementary (h : Polarized w a Q B) :
    ∃ τ : Equiv.Perm (Fin r), ∀ i, a (τ i) = w - a i := by
  let M := B.transpose * ((formMatrix Q).transpose * B)
  have he (i j) : M i j = pairing Q (B.col i) (B.col j) := by
    rw [pairing_eq_dotProduct]
    rfl
  have hd : M.det ≠ 0 := by
    simp only [M,det_mul,det_transpose]
    exact mul_ne_zero h.basis (mul_ne_zero (formMatrix_det h) h.basis)
  rw [Matrix.det_apply'] at hd
  obtain ⟨τ,_,hτ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  refine ⟨τ,fun i => ?_⟩
  have hp := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hτ) i (Finset.mem_univ i)
  by_contra! hh
  apply hp
  rw [he]
  exact h.orthogonal _ _ _ _ (column_in_piece a B _) (column_in_piece a B _) (by omega)

theorem nonempty_faces {k : ℕ} {f : Fin k → ℝ} {b : ℝ} (hb : 0 < b) {T : List (Index k)}
    (h : admissible (minimum f) b T) (I : Index k) (hi : I ∈ T ++ [Finset.univ]) : I.Nonempty := by
  have he : I = Finset.univ ∨ I ∈ T := by simpa [or_comm] using hi
  have hp := hb.trans_le (RayDegree.face_height h he)
  by_contra hh
  rw [minimum,dif_neg hh] at hp
  exact lt_irrefl _ hp
end
end ZilberPink.Coordinates.JointCusp.StepFrame
