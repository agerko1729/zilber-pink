import ZilberPink.SpinSquareAction

/-!
# Removing the scalar sign from the ternary action
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function
noncomputable section

variable {K : Type*} [CommRing K] {n : ℕ}

def twist (A : Square 3 K) := A.det • A

def act (A : Square 2 K) := A.det • sym A

theorem twist_one : twist (1 : Square 3 K) = 1 := by simp [twist]
theorem act_one : act (1 : Square 2 K) = 1 := by simp [act,sym_one]

theorem twist_mul (A B : Square 3 K) : twist (A*B) = twist A * twist B := by
  simp only [twist,det_mul,smul_mul_assoc,mul_smul_comm,smul_smul]
  rw [mul_comm A.det]

theorem act_mul (A B : Square 2 K) : act (A*B) = act A * act B := by
  simp only [act,det_mul,sym_mul,smul_mul_assoc,mul_smul_comm,smul_smul]
  rw [mul_comm A.det]

theorem twist_sym (u : K) (B : Square 2 K) (hu : u^2 = 1) (hb : B.det^2 = 1) :
    twist (u • sym B) = act B := by
  simp only [twist,det_smul,Fintype.card_fin,sym_det,smul_smul,act]
  rw [show u^3 * B.det^3 * u = (u^2)^2 * B.det^2 * B.det by ring,hu,hb]
  simp

def flip : Square 2 ℤ := !![-1,0;0,1]
theorem flip_det : flip.det = -1 := by norm_num [flip,det_fin_two]
theorem flip_mul : flip*flip = 1 := by
  ext i j;fin_cases i <;> fin_cases j <;> simp [flip,mul_apply,Fin.sum_univ_two]

def cx (A : Square n ℤ) : Mat n := A.map (Int.castRingHom ℂ)
theorem cx_mul (A B : Square n ℤ) : cx (A*B) = cx A * cx B := Matrix.map_mul
theorem cx_one : cx (1 : Square n ℤ) = 1 := by simp [cx]
theorem cx_det (A : Square n ℤ) : (cx A).det = (A.det:ℂ) := ((Int.castRingHom ℂ).map_det A).symm
theorem cx_neg (A : Square n ℤ) : cx (-A) = -cx A := by ext;exact Int.cast_neg _
theorem cx_sym (A : Square 2 ℤ) : cx (sym A) = sym (cx A) := (sym_map _ _).symm
theorem cx_smul (c : ℤ) (A : Square n ℤ) : cx (c • A) = (c:ℂ) • cx A := by
  ext;exact Int.cast_mul _ _
theorem cx_twist (A : Square 3 ℤ) : cx (twist A) = twist (cx A) := by rw [twist,twist,cx_det,cx_smul]
theorem cx_act (A : Square 2 ℤ) : cx (act A) = act (cx A) := by rw [act,act,cx_det,cx_smul,cx_sym]

def reversal (B : Square 2 ℤ) : Prop := B = 1 ∨ B = flip

theorem reversal.self {B : Square 2 ℤ} (h : reversal B) : B*B = 1 := by
  rcases h with rfl|rfl
  · exact one_mul _
  exact flip_mul

theorem reversal.det {B : Square 2 ℤ} (h : reversal B) : B.det^2 = 1 := by
  rw [pow_two,←det_mul,h.self,det_one]

theorem reversal.twice {B : Square 2 ℤ} (h : reversal B) : cx (act B) * cx (act B) = 1 := by
  rw [←cx_mul,←act_mul,h.self,act_one,cx_one]

theorem flip_vec (v : Vec 3) : (cx (act flip)).mulVec v = ![-v 0,v 1,-v 2] := by
  funext i
  rw [act,flip_det]
  fin_cases i <;> simp [mulVec,dotProduct,Fin.sum_univ_three,cx,sym,flip]

end
end ZilberPink.Fuchsian.SpinSquare
