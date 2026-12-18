import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Column spaces and Plücker coordinates

The ordered maximal minors of a full column rank matrix determine
its column space. To recover a basis, choose a nonvanishing minor
and normalize those rows to the identity. Cramer's rule expresses
the resulting entries as ratios of minors.
-/

namespace ZilberPink.Plucker

open Matrix

variable {I : Type*} {k : ℕ} {A B : Matrix I (Fin k) ℂ}

/-- All ordered maximal minors, including tuples with repeated rows. -/
noncomputable def minors (A : Matrix I (Fin k) ℂ) : (Fin k → I) → ℂ :=
  fun s => (A.submatrix s id).det

theorem minors_ne_zero [Fintype I] (hA : LinearIndependent ℂ A.col) : minors A ≠ 0 := by
  have ht : LinearIndependent ℂ A.transpose.row := hA
  have h : k ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range A.row)) := by
    rw [← A.rank_eq_finrank_span_row, ← rank_transpose A, ht.rank_matrix, Fintype.card_fin]
  obtain ⟨b, hb, _, hind⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (Set.range A.row)
  choose s hs using fun j => hb (Fin.castLE h j)
  have he : (A.submatrix s id).row = b ∘ Fin.castLE h := funext hs
  have hi : LinearIndependent ℂ (A.submatrix s id).row :=
    he.symm ▸ hind.comp _ (Fin.castLE_injective h)
  have hu := linearIndependent_rows_iff_isUnit.mp hi
  exact fun hz => ((isUnit_iff_isUnit_det _).mp hu).ne_zero (congrFun hz s)

/-- Changing the column basis multiplies each minor by the determinant
of the change matrix. -/
theorem minors_mul_right (A : Matrix I (Fin k) ℂ) (C : Matrix (Fin k) (Fin k) ℂ) :
    minors (A * C) = C.det • minors A := by
  funext s
  change ((A.submatrix s id) * C).det = C.det * (A.submatrix s id).det
  rw [det_mul, mul_comm]

private theorem span_le_iff :
    Submodule.span ℂ (Set.range B.col) ≤ Submodule.span ℂ (Set.range A.col) ↔
      ∃ C : Matrix (Fin k) (Fin k) ℂ, B = A * C := by
  rw [Submodule.span_le, ← range_mulVecLin]
  constructor
  · intro h
    have hx (j : Fin k) : ∃ v, A.mulVec v = B.col j := h (Set.mem_range_self j)
    choose v hv using hx
    refine ⟨fun i j => v j i, ?_⟩
    ext i j
    exact (congrFun (hv j) i).symm
  · rintro ⟨C, rfl⟩ _ ⟨j, rfl⟩
    exact ⟨C.col j, rfl⟩

/-- Normalized column entries in the affine Plücker chart at row tuple
`s`. The formula also holds for a vanishing minor by totalized division. -/
theorem normalized_entry (A : Matrix I (Fin k) ℂ) (s : Fin k → I) (i : I) (j : Fin k) :
    (A * (A.submatrix s id)⁻¹) i j = minors A (Function.update s j i) / minors A s := by
  let D := A.submatrix s id
  have he : A.submatrix (Function.update s j i) id = D.updateRow j (A i) := by
    ext l p
    by_cases h : l = j <;> simp [D, updateRow_apply, h]
  have hm : minors A (Function.update s j i) = (A * D.adjugate) i j := by
    rw [minors, he, ← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose]
    simp only [mulVec, dotProduct, transpose_apply, mul_apply, mul_comm]
  change (A * D⁻¹) i j = _ / D.det
  rw [hm, inv_def, Ring.inverse_eq_inv, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul,
    inv_mul_eq_div]

private theorem span_normalized (A : Matrix I (Fin k) ℂ) {s : Fin k → I}
    (hs : minors A s ≠ 0) :
    Submodule.span ℂ (Set.range (A * (A.submatrix s id)⁻¹).col) =
      Submodule.span ℂ (Set.range A.col) := by
  apply le_antisymm (span_le_iff.mpr ⟨_, rfl⟩)
  refine span_le_iff.mpr ⟨A.submatrix s id, ?_⟩
  rw [Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hs), Matrix.mul_one]

/-- Two independent column families span the same space exactly when
their ordered maximal minors are proportional by a nonzero scalar. -/
theorem span_eq_iff [Fintype I] (hA : LinearIndependent ℂ A.col)
    (hB : LinearIndependent ℂ B.col) :
    Submodule.span ℂ (Set.range A.col) = Submodule.span ℂ (Set.range B.col) ↔
      ∃ c : ℂ, c ≠ 0 ∧ minors B = c • minors A := by
  constructor
  · intro h
    obtain ⟨C, hC⟩ := span_le_iff.mp h.ge
    have he : minors B = C.det • minors A := by rw [hC, minors_mul_right]
    refine ⟨C.det, ?_, he⟩
    intro hz
    rw [hz, zero_smul] at he
    exact minors_ne_zero hB he
  · rintro ⟨c, hc, he⟩
    obtain ⟨s, hs⟩ : ∃ s, minors A s ≠ 0 := by
      by_contra! hz
      exact minors_ne_zero hA (funext hz)
    have hb : minors B s ≠ 0 := by
      rw [he, Pi.smul_apply, smul_eq_mul]
      exact mul_ne_zero hc hs
    have hn : A * (A.submatrix s id)⁻¹ = B * (B.submatrix s id)⁻¹ := by
      ext i j
      rw [normalized_entry, normalized_entry, he, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
        smul_eq_mul, mul_div_mul_left _ _ hc]
    rw [← span_normalized A hs, ← span_normalized B hb, hn]

end ZilberPink.Plucker
