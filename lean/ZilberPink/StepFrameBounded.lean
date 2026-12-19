import ZilberPink.StepFrameContraction
import ZilberPink.StepFrameScale

/-!
# Bounding all projector entries in the scaled frame
-/

namespace ZilberPink.Coordinates.JointCusp.StepFrame

open Function Set Filter
open scoped Topology
noncomputable section

open Matrix SplitAnalytic
variable {r : ℕ} {w : ℤ} (a : Fin r → ℤ) (τ : Equiv.Perm (Fin r)) (p : ℤ) (L : Mat r)

open DiskMetric

theorem size_one (j : Fin r) : size (Pi.single j 1) = 1 := by
  classical
  simp [size,Pi.single_apply,apply_ite]

theorem scaled_bound {Q : Matrix (Fin r) (Fin r) ℚ} {B E : Mat r} (hB : Polarized w a Q B)
    (he : E.det ≠ 0) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v, size (E.mulVec v) ≤ C * sq w a Q B v ∧ sq w a Q B v ≤ C * size (E.mulVec v))
    (i j : Fin r) : ‖(E * projector a B p * E⁻¹) i j‖ ≤ C := by
  let P := projector a B p
  let v := E⁻¹.mulVec (Pi.single j 1)
  have hs : size (E.mulVec v) = 1 := by
    rw [show v = E⁻¹.mulVec (Pi.single j 1) from rfl,mulVec_mulVec,
      mul_nonsing_inv E (isUnit_iff_ne_zero.mpr he),one_mulVec,size_one]
  have hv := (h v).2
  rw [hs,mul_one] at hv
  have hm := (h (P.mulVec v)).1.trans
    (mul_le_mul_of_nonneg_left ((contraction a p hB v).trans hv) hC)
  have hq : ‖E.mulVec (P.mulVec v) i‖^2 ≤ size (E.mulVec (P.mulVec v)) :=
    Finset.single_le_sum (fun l _ => _root_.sq_nonneg ‖E.mulVec (P.mulVec v) l‖) (Finset.mem_univ i)
  have hf := hq.trans hm
  rw [show v = E⁻¹.mulVec (Pi.single j 1) from rfl,mulVec_mulVec,mulVec_mulVec,
    mulVec_single_one,col_apply,← pow_two] at hf
  exact (sq_le_sq₀ (norm_nonneg _) hC).mp hf
end
end ZilberPink.Coordinates.JointCusp.StepFrame
