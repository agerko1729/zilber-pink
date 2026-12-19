import ZilberPink.CMHeightGrade
import ZilberPink.CMHeightIntrinsic

/-!
# Integral squares for an elliptic grading in a reduced marking

For a root of $az²+bz+c=0$ put $t=2az+b$. Multiplying the
grading by $t$ gives an integral matrix with eigenvalues $t,-t$.
Since $t²=-m$, the entries after scaling by $m$ square to integers.
-/

namespace ZilberPink.Legendre.CM

open UpperHalfPlane MatrixGroups
noncomputable section

open Coordinates UpperCharts
variable {z : ℂ} {m : ℕ} {a b c : ℤ}

theorem modularChange_grade (g : SL(2,ℤ)) (hz : 0 < z.im) :
    grade 1 label ((modularChange g).l * splitting z) = grade 1 label (splitting (frac g z)) := by
  let A := (modularChange g).l * splitting z
  let B := splitting (frac g z)
  have hd : 0 < (g:MatZ).det := by rw [g.property]; exact zero_lt_one
  have hB := polarized (frac_pos hd hz)
  have hA := (polarized hz).of_rational_isometry hB (modularChange g) (modularChange_isometry g)
  let d := ![row g z 1,star (row g z 1)]
  have hr : row g z 0 = frac g z * row g z 1 := (div_mul_cancel₀ _ (row_ne hd hz)).symm
  have hl (i j) : (modularChange g).l i j = (g i j:ℂ) := rfl
  have he : A = B * Matrix.diagonal d := by
    ext i j
    rw [Matrix.mul_diagonal]
    fin_cases i <;> fin_cases j <;>
      simp [A,B,d,Matrix.mul_apply,Fin.sum_univ_two,hl,splitting,frame,row,star_mul,mul_comm]
    · simpa [row,mul_comm] using hr
    · simpa [row,star_mul,mul_comm] using congrArg star hr
  let v := fun i => ((2 * label i - 1:ℤ):ℂ)
  have hc : Matrix.diagonal d * Matrix.diagonal v = Matrix.diagonal v * Matrix.diagonal d := by
    simp [Matrix.diagonal_mul_diagonal,mul_comm]
  have hu : A * Matrix.diagonal v = (grade 1 label B) * A := by
    rw [he,grade]
    simp only [mul_assoc,← mul_assoc B⁻¹ B,B.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hB.basis),one_mul,hc]
    rfl
  change A * Matrix.diagonal v * A⁻¹ = grade 1 label B
  rw [hu,mul_assoc,A.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hA.basis),mul_one]

def endoGrade (a b c : ℤ) : MatZ := !![-b,-2*c;2*a,b]

theorem Equation.grade_formula (h : Equation m z a b c) :
    (2*(a:ℂ)*z+b) • grade 1 label (splitting z) = (endoGrade a b c).map (Int.castRingHom ℂ) := by
  have he : 2*(a:ℂ)*z+b = Complex.I * Real.sqrt m := by
    rw [h.eq_root,formRoot]
    field_simp [Int.cast_ne_zero.mpr h.pos.ne']
    ring
  have ht : 2*(a:ℂ)*star z+b = -(2*a*z+b) := by
    rw [he]
    simpa [star_mul,mul_comm,mul_left_comm,mul_assoc] using congrArg star he
  have hr : (a:ℂ)*(star z)^2+b*star z+c = 0 := by
    simpa [star_mul,mul_comm] using congrArg star h.root
  let T := (endoGrade a b c).map (Int.castRingHom ℂ)
  let B := splitting z
  let d := fun i => ((2*label i-1:ℤ):ℂ)
  have hv : (2*(a:ℂ)*z+b) • (B * Matrix.diagonal d) = T * B := by
    ext i j
    rw [Matrix.smul_apply,Matrix.mul_diagonal]
    fin_cases i <;> fin_cases j <;> norm_num [T,endoGrade,B,splitting,frame,d,label,
      Matrix.mul_apply,Fin.sum_univ_two]
    · linear_combination 2 * h.root
    · rw [← Complex.star_def]
      linear_combination 2 * hr - star z * ht
    · rw [← Complex.star_def]
      linear_combination -ht
  change _ • (B * Matrix.diagonal d * B⁻¹) = T
  rw [← smul_mul_assoc,hv,mul_assoc,B.mul_nonsing_inv (isUnit_iff_ne_zero.mpr (polarized h.upper).basis),mul_one]

theorem Equation.grade_bound (h : Equation m z a b c)
    (ha : |a| ≤ (m:ℤ)) (hb : |b| ≤ (m:ℤ)) (hc : |c| ≤ (m:ℤ)) :
    GradeCost (grade 1 label (splitting z)) (2*m^2) := by
  let t := 2*(a:ℂ)*z+b
  have ht : t^2 = -(m:ℂ) := by
    have hd : 4*(a:ℂ)*c-b^2 = m := by exact_mod_cast h.discr
    unfold t
    linear_combination 4*a*h.root - hd
  have hu : ‖t‖ ≤ (m:ℝ) := by
    have hh := congrArg norm ht
    rw [norm_pow,norm_neg,Complex.norm_natCast] at hh
    have hm : (1:ℝ) ≤ m := Nat.one_le_cast.mpr h.m_pos
    nlinarith
  refine ⟨m,h.m_pos,by nlinarith [h.m_pos],fun i j => ?_⟩
  let v := endoGrade a b c i j
  have hv : ‖(v:ℂ)‖ ≤ 2*(m:ℝ) := by
    rw [Complex.norm_intCast,← Int.cast_abs]
    have he : |v| ≤ 2*(m:ℤ) := by
      fin_cases i <;> fin_cases j <;> simp [v,endoGrade,abs_mul] <;> omega
    exact_mod_cast he
  have he : t * grade 1 label (splitting z) i j = (v:ℂ) := congrFun (congrFun h.grade_formula i) j
  have hf : (m:ℂ)*grade 1 label (splitting z) i j = -t*(v:ℂ) := by
    rw [← he,← mul_assoc,neg_mul,← pow_two,ht,neg_neg]
  rw [hf]
  refine ⟨(show IntSquare (-t) from ⟨-(m:ℤ),by simp [ht]⟩).mul (IntSquare.intCast v),?_⟩
  rw [norm_mul,norm_neg,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact (mul_le_mul hu hv (norm_nonneg _) (Nat.cast_nonneg _)).trans_eq (by ring)

theorem exists_marked_grade_bound (hz : z ∈ Points m) :
    ∃ e : RationalChange 2, e.integral ∧
      (∀ v w, pairing form (e.l.mulVec v) (e.l.mulVec w) = pairing form v w) ∧
      Polarized 1 label form (e.l * splitting z) ∧ GradeCost (grade 1 label (e.l * splitting z)) (2*m^2) := by
  obtain ⟨a,b,c,h⟩ := hz
  obtain ⟨g,u,v,w,he,hu,hv,hw⟩ := h.exists_reduced
  refine ⟨modularChange g,modularChange_integral g,modularChange_isometry g,
    (polarized h.upper).of_rational_isometry (polarized he.upper) _ (modularChange_isometry g),?_⟩
  rw [modularChange_grade g h.upper]
  exact he.grade_bound hu hv hw

end
end ZilberPink.Legendre.CM
