import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Correction using a full rank minor

Solve on the selected rows and subtract the solution in the
selected columns. Equality of kernels for the full matrix and the
selected rows makes every equation vanish after this correction.
-/

namespace ZilberPink.MinorCorrection

open Matrix Module

variable {I J K : Type*} [Field K] {r : ℕ}

/-- Insert coefficients at the indicated columns, summing repetitions. -/
noncomputable def embed (col : Fin r → J) (u : Fin r → K) : J → K := by
  classical
  exact ∑ t, Pi.single (col t) (u t)

variable [Fintype J] (A : Matrix I J K) (row : Fin r → I) (col : Fin r → J)

theorem mulVec_embed (u : Fin r → K) :
    A.mulVec (embed col u) ∘ row = (A.submatrix row col).mulVec u := by
  classical
  funext i
  change dotProduct (A (row i)) (∑ t, Pi.single (col t) (u t)) = ∑ t, A (row i) (col t) * u t
  simp only [dotProduct_sum, dotProduct_single]

/-- Equations at the selected rows imply all the other equations. -/
theorem mulVec_eq_zero_of_selected (hr : A.rank = r) (hd : (A.submatrix row col).det ≠ 0)
    {v : J → K} (hv : A.mulVec v ∘ row = 0) : A.mulVec v = 0 := by
  let B := A.submatrix row id
  have hl : A.mulVecLin.ker ≤ B.mulVecLin.ker := by
    intro w hw
    change A.mulVec w = 0 at hw
    change A.mulVec w ∘ row = 0
    rw [hw]
    rfl
  have hr' : (A.submatrix row col).rank = r := by
    simpa using (linearIndependent_rows_of_det_ne_zero hd).rank_matrix
  have hh : (A.submatrix row col).rank ≤ B.rank := B.rank_submatrix_le id col
  have he : B.rank = A.rank :=
    le_antisymm (A.rank_submatrix_le row id) (hr.le.trans (hr'.ge.trans hh))
  have ha := A.mulVecLin.finrank_range_add_finrank_ker
  have hb := B.mulVecLin.finrank_range_add_finrank_ker
  change finrank K B.mulVecLin.range = finrank K A.mulVecLin.range at he
  have hk := Submodule.eq_of_le_of_finrank_eq hl (by omega)
  exact hk.ge (show v ∈ B.mulVecLin.ker from hv)

/-- The correction computed from the residual at the selected rows. -/
noncomputable def correction (v : J → K) : J → K :=
  embed col (((A.submatrix row col)⁻¹).mulVec (A.mulVec v ∘ row))

/-- The corrected vector. -/
noncomputable def corrected (v : J → K) : J → K := v - correction A row col v

theorem selected_corrected (hd : (A.submatrix row col).det ≠ 0) (v : J → K) :
    A.mulVec (corrected A row col v) ∘ row = 0 := by
  rw [corrected, mulVec_sub]
  change (A.mulVec v ∘ row) - (A.mulVec (correction A row col v) ∘ row) = 0
  rw [correction, mulVec_embed, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),
    one_mulVec, sub_self]

theorem mulVec_corrected (hr : A.rank = r) (hd : (A.submatrix row col).det ≠ 0) (v : J → K) :
    A.mulVec (corrected A row col v) = 0 :=
  mulVec_eq_zero_of_selected A row col hr hd (selected_corrected A row col hd v)

end ZilberPink.MinorCorrection
