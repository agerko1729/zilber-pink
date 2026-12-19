import ZilberPink.IsogenyHeightHermite
import ZilberPink.ABNComparison

/-! # Explicit elliptic grading and diagonal entries of the Weil form -/

namespace ZilberPink.Legendre.IsogenyHeight

open Coordinates CM
noncomputable section
open UpperCharts
variable {z w : ℂ}

theorem scaled_grade (hz : 0 < z.im) :
    (z-star z) • grade 1 label (splitting z) = !![z+star z,-2*z*star z;2,-(z+star z)] := by
  let B := splitting z
  let T : Mat 2 := !![z+star z,-2*z*star z;2,-(z+star z)]
  let D := Matrix.diagonal (fun j => ((2*label j-1:ℤ):ℂ))
  have he : (z-star z) • (B*D) = T*B := by
    ext i j
    rw [Matrix.smul_apply,Matrix.mul_diagonal,Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;> simp [label,B,splitting,frame,T,Fin.sum_univ_two] <;> ring
  change (z-star z) • (B*D*B⁻¹) = T
  rw [← smul_mul_assoc,he,mul_assoc,B.mul_nonsing_inv (isUnit_iff_ne_zero.mpr (polarized hz).basis),mul_one]

theorem matches_of_grade (hz : 0 < z.im) (hw : 0 < w.im) {T : Mat 2}
    (h : T * grade 1 label (splitting z) = grade 1 label (splitting w) * T) : Matches T z w := by
  let v := ![z,1]
  have he : (grade 1 label (splitting z)).mulVec v = v := by
    have hv := grade_piece 1 (polarized hz).basis ((UpperCharts.first z _ v).mpr (by simp [v]))
    simpa only [show ((2*1-1:ℤ):ℂ) = 1 by norm_num,one_smul] using hv
  let U := grade 1 label (splitting w)
  have hh : U.mulVec (T.mulVec v) = T.mulVec v := by
    rw [Matrix.mulVec_mulVec,← h,← Matrix.mulVec_mulVec,he]
  have hv : ((w-star w) • U).mulVec (T.mulVec v) = (w-star w) • T.mulVec v := by rw [Matrix.smul_mulVec,hh]
  rw [scaled_grade hw] at hv
  have ht := congrFun hv 1
  simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two,v] at ht
  unfold Matches
  linear_combination ht / 2

theorem weil_grade (B : Mat 2) :
    torusOperator 1 label B Complex.I = Complex.I • grade 1 label B := by
  have hd : Matrix.diagonal (fun j => Complex.I^label j * (star Complex.I)^(1-label j)) =
      Complex.I • Matrix.diagonal (fun j => ((2*label j-1:ℤ):ℂ)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [label,Matrix.smul_apply]
  rw [torusOperator,hd,mul_smul_comm,smul_mul_assoc,grade]

theorem weil_diagonal (hz : 0 < z.im) (i : Fin 2) :
    z.im * (weilForm 1 label form (splitting z) i i).re = if i = 0 then 1 else Complex.normSq z := by
  let A := weilForm 1 label form (splitting z)
  let T : Mat 2 := !![z+star z,-2*z*star z;2,-(z+star z)]
  have he : (2*(z.im:ℂ)) • A = (form.map (algebraMap ℚ ℂ)).transpose * T := by
    unfold A weilForm
    rw [weil_grade,← mul_smul_comm,smul_smul,show 2*(z.im:ℂ)*Complex.I = z - star z by
      apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
      ring,scaled_grade hz]
  change z.im * (A i i).re = _
  have hh := congrArg (fun M : Mat 2 => (M i i).re) he
  fin_cases i <;> simp [Matrix.mul_apply,Fin.sum_univ_two,Matrix.smul_apply,form,T,
    Complex.mul_re,Complex.mul_im,Complex.normSq_apply] at hh ⊢ <;> nlinarith only [hh]

end
end ZilberPink.Legendre.IsogenyHeight
