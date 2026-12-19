import ZilberPink.ACBConjugator
import ZilberPink.WeilHarmonicGrade

/-!
# Off-diagonal projection products controlled by the grading difference

The denominators are differences of distinct integral
Hodge-circle weights.
-/

namespace ZilberPink.Coordinates.PuncturedLine

open Matrix Filter Set WeilHarmonic
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {B C : Mat r}

private theorem grade_parts (h : Polarized w a Q B) (p : ℤ) :
    grade w a B * parts a B p = ((2*p-w:ℤ):ℂ) • parts a B p ∧
    parts a B p * grade w a B = ((2*p-w:ℤ):ℂ) • parts a B p := by
  constructor
  · apply matrix_eq_of_piece (a := a) h.basis
    intro q v hv
    rw [← mulVec_mulVec,smul_mulVec,parts_piece h.basis hv]
    by_cases he : p = q
    · subst q; simp only [ite_true,grade_piece w h.basis hv]
    simp only [if_neg he,mulVec_zero,smul_zero]
  apply matrix_eq_of_piece (a := a) h.basis
  intro q v hv
  rw [← mulVec_mulVec,grade_piece w h.basis hv,mulVec_smul,smul_mulVec,parts_piece h.basis hv]
  by_cases he : p = q
  · subst q; rfl
  simp only [if_neg he,smul_zero]

theorem parts_cross_grade (hB : Polarized w a Q B) (hC : Polarized w a Q C) {p q : ℤ} (hpq : p ≠ q) :
    parts a C p * parts a B q = ((2*(p-q):ℤ):ℂ)⁻¹ • (parts a C p * (grade w a C - grade w a B) * parts a B q) := by
  have hn : ((2*(p-q):ℤ):ℂ) ≠ 0 := by exact_mod_cast (show 2*(p-q) ≠ 0 by omega)
  rw [mul_sub (parts a C p),sub_mul,(grade_parts hC p).2,mul_assoc (parts a C p),(grade_parts hB q).1,
    Matrix.smul_mul,Matrix.mul_smul,← sub_smul,← Int.cast_sub,show 2*p-w-(2*q-w)=2*(p-q) by omega,
    smul_smul,inv_mul_cancel₀ hn,one_smul]

private theorem sum_parts (h : Polarized w a Q B) : (∑ p ∈ Finset.univ.image a, parts a B p) = 1 := by
  have hh := (splits_parts h).align_self
  simpa only [align,(splits_parts h).mul,ite_true] using hh

theorem align_defect (hB : Polarized w a Q B) (hC : Polarized w a Q C) :
    1 - align a (parts a C) (parts a B) =
      ∑ p ∈ Finset.univ.image a, ∑ q ∈ (Finset.univ.image a).erase p, parts a C p * parts a B q := by
  rw [← sum_parts hC,align,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  rw [sub_eq_iff_eq_add,Finset.sum_erase_add _ _ hp,← Finset.mul_sum,sum_parts hB,mul_one]

end
end ZilberPink.Coordinates.PuncturedLine
