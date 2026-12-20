import ZilberPink.UpperChartsDefs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The symmetric-square action on a split ternary conic
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function
noncomputable section

abbrev Square (n : ℕ) (K : Type*) := Matrix (Fin n) (Fin n) K

variable {K : Type*} [CommRing K]

def sym (A : Square 2 K) : Square 3 K :=
  let a := A 0 0
  let b := A 0 1
  let c := A 1 0
  let d := A 1 1
  !![a^2,2*a*b,b^2;
     a*c,a*d+b*c,b*d;
     c^2,2*c*d,d^2]

def quad (v : Fin 3 → K) := v 0*v 2 - v 1^2

def sq (v : Fin 2 → K) : Fin 3 → K := ![v 0^2,v 0*v 1,v 1^2]

theorem sym_one : sym (1 : Square 2 K) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sym]

theorem sym_mul (A B : Square 2 K) : sym (A*B) = sym A * sym B := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sym,mul_apply,Fin.sum_univ_three,Fin.sum_univ_two] <;> ring

theorem sym_det (A : Square 2 K) : (sym A).det = A.det^3 := by
  rw [det_fin_three,det_fin_two]
  simp [sym]
  ring

theorem sym_neg (A : Square 2 K) : sym (-A) = sym A := by simp [sym]

theorem sym_map {L : Type*} [CommRing L] (f : K →+* L) (A : Square 2 K) :
    sym (A.map f) = (sym A).map f := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sym,map_ofNat]

theorem sq_action (A : Square 2 K) (v : Fin 2 → K) :
    sq (A.mulVec v) = (sym A).mulVec (sq v) := by
  funext i
  fin_cases i <;> simp [sq,sym,mulVec,dotProduct,Fin.sum_univ_two,Fin.sum_univ_three] <;> ring

theorem quad_action (A : Square 2 K) (v : Fin 3 → K) :
    quad ((sym A).mulVec v) = A.det^2 * quad v := by
  simp [quad,sym,mulVec,dotProduct,Fin.sum_univ_three,det_fin_two]
  ring

theorem quad_smul (a : K) (v : Fin 3 → K) : quad (a • v) = a^2 * quad v := by
  simp [quad];ring

theorem sq_neg (v : Fin 2 → K) : sq (-v) = sq v := by simp [sq]

theorem sq_eq [IsDomain K] {v w : Fin 2 → K} (hw : w 1 ≠ 0) (he : sq v = sq w) :
    v = w ∨ v = -w := by
  have h : v 1 ^ 2 = w 1 ^ 2 := congrFun he 2
  have hn : v 0 * v 1 = w 0 * w 1 := congrFun he 1
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with hp|hp
  · left
    rw [hp] at hn
    funext i
    fin_cases i
    · exact mul_right_cancel₀ hw hn
    exact hp
  · right
    rw [hp,mul_neg] at hn
    funext i
    fin_cases i
    · exact mul_right_cancel₀ hw (by rw [neg_mul,←hn,neg_neg] : v 0 * w 1 = -w 0 * w 1)
    exact hp

end
end ZilberPink.Fuchsian.SpinSquare
