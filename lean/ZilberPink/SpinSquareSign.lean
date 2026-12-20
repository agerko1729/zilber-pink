import ZilberPink.SpinSquareTwist
import ZilberPink.CMMatrices

/-!
# Choosing a unique integral lift on two oriented lines
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function
noncomputable section

open Legendre.CM

def slope (v : Vec 2) := v 0 / v 1

def Upper (v : Vec 2) := 0 < (slope v).im

variable {v w : Vec 2} {A B : Square 2 ℤ}

theorem Upper.ne (hv : Upper v) : v 1 ≠ 0 := by
  intro h
  simp [Upper,slope,h] at hv

theorem row_mul (A : Square 2 ℤ) (hv : Upper v) (i : Fin 2) :
    row A (slope v) i * v 1 = (cx A).mulVec v i := by
  simp only [Legendre.CM.row,slope,add_mul,mul_assoc,div_mul_cancel₀ _ hv.ne,mulVec,dotProduct,Fin.sum_univ_two]
  rfl

theorem Upper.unique (hv : Upper v) (h : (cx A).mulVec v = (cx B).mulVec v) : A = B := by
  ext i j
  have ht : row A (slope v) i = row B (slope v) i :=
    mul_right_cancel₀ hv.ne (by rw [row_mul _ hv,row_mul _ hv,h])
  have he : A i 0 = B i 0 := by
    have hg : (A i 0 : ℝ)*(slope v).im = (B i 0 : ℝ)*(slope v).im := by
      simpa [Legendre.CM.row,Complex.mul_im] using congrArg Complex.im ht
    exact_mod_cast mul_right_cancel₀ hv.ne' hg
  fin_cases j
  · exact he
  simpa [Legendre.CM.row,he] using ht

theorem Upper.mobius (hv : Upper v) (hw : Upper w) (h : (cx A).mulVec w = v) :
    row A (slope w) 0 = slope v * row A (slope w) 1 := by
  apply mul_right_cancel₀ hw.ne
  rw [mul_assoc,row_mul _ hw,row_mul _ hw,h,slope,div_mul_cancel₀ _ hv.ne]

theorem Upper.determinant (hv : Upper v) (hw : Upper w) (hd : A.det^2 = 1)
    (he : (cx (act A)).mulVec (sq w) = sq v) : A.det = 1 := by
  rw [cx_act,act,smul_mulVec,←sq_action] at he
  let t := (cx A).mulVec w
  let c := (cx A).det
  have hx : c*t 1^2 = v 1^2 := congrFun he 2
  have hy : c*(t 0*t 1) = v 0*v 1 := congrFun he 1
  have hk : t 1 ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide),mul_zero] at hx
    exact pow_ne_zero 2 hv.ne hx.symm
  have hl : slope t = slope v := by
    apply (div_eq_div_iff hk hv.ne).mpr
    apply mul_right_cancel₀ hv.ne
    linear_combination t 1 * hy - t 0 * hx
  have ho : frac A (slope w) = slope t := by
    unfold frac
    rw [←mul_div_mul_right _ _ hw.ne,row_mul _ hw,row_mul _ hw]
    rfl
  have hu : 0 < (frac A (slope w)).im := by rw [ho,hl];exact hv
  rw [frac_im] at hu
  rcases sq_eq_one_iff.mp hd with h|h
  · exact h
  rw [h,Int.cast_neg,Int.cast_one,neg_one_mul] at hu
  exact (hu.not_ge (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hw.le) (Complex.normSq_nonneg _))).elim

theorem Upper.lift (hv : Upper v) (hw : Upper w) (hd : A.det^2 = 1)
    (he : (cx (act A)).mulVec (sq w) = sq v) :
    ∃ B : Square 2 ℤ, B.det = 1 ∧ sym B = act A ∧ (cx B).mulVec w = v := by
  have hh := hv.determinant hw hd he
  rw [act,hh,one_smul] at he ⊢
  rw [cx_sym,←sq_action] at he
  rcases sq_eq hv.ne he with h|h
  · exact ⟨A,hh,rfl,h⟩
  exact ⟨-A,by simpa [det_fin_two] using hh,sym_neg _,by rw [cx_neg,neg_mulVec,h,neg_neg]⟩

end
end ZilberPink.Fuchsian.SpinSquare
