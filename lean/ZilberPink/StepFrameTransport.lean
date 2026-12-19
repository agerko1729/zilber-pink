import ZilberPink.StepFrameScale

/-!
# Conjugating a frame map by the Hodge norm weights
-/

namespace ZilberPink.Coordinates.JointCusp.StepFrame

open Function Set Filter
open scoped Topology
noncomputable section

open Matrix SplitAnalytic
variable {r : ℕ} {w : ℤ} (a : Fin r → ℤ) (τ : Equiv.Perm (Fin r)) (p : ℤ) (L : Mat r)

open Module Tower
variable (b c : Basis (Fin r) ℂ (Vec r)) (s : Fin r → ℝ)

def transfer (A : Mat r) := change c s * A * (change b s)⁻¹

theorem change_column (j : Fin r) :
    (change b s).mulVec (b j) = (Real.sqrt (s j):ℂ) • Pi.single j 1 := by
  ext i
  rw [change_apply,Basis.coord_apply,Basis.repr_self_apply]
  by_cases he : i = j
  · subst j; simp
  simp [he,Ne.symm he]

theorem transfer_column (hs : ∀ i, 0 < s i) (A : Mat r) (i j : Fin r) :
    transfer b c s A i j * (Real.sqrt (s j):ℂ) = Real.sqrt (s i) * c.coord i (A.mulVec (b j)) := by
  have he : transfer b c s A * change b s = change c s * A := by
    rw [transfer,mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (change_det b s hs)),mul_one]
  have hf := congrArg (fun T : Mat r => T.mulVec (b j)) he
  dsimp only at hf
  rw [← mulVec_mulVec,← mulVec_mulVec,change_column,mulVec_smul,mulVec_single_one] at hf
  have hh := congrFun hf i
  rw [change_apply,Pi.smul_apply,smul_eq_mul,col_apply,mul_comm] at hh
  exact hh

theorem transfer_bound (hs : ∀ i, 0 < s i) (A : Mat r) (i j : Fin r) {x : ℝ} (hx : 0 ≤ x)
    (hg : c.coord i (A.mulVec (b j)) ≠ 0 → s i * x^2 ≤ s j) :
    ‖transfer b c s A i j‖ * x ≤ ‖c.coord i (A.mulVec (b j))‖ := by
  have he := congrArg norm (transfer_column b c s hs A i j)
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)] at he
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr (hs j))
  rw [mul_right_comm,he,mul_right_comm,mul_comm _ (Real.sqrt (s j))]
  by_cases h : c.coord i (A.mulVec (b j)) = 0
  · simp [h]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  simpa [Real.sqrt_mul (hs i).le,Real.sqrt_sq hx] using Real.sqrt_le_sqrt (hg h)
end
end ZilberPink.Coordinates.JointCusp.StepFrame
