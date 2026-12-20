import ZilberPink.BraidTwistTravel

/-! The two shear matrices obtained in the chart at the base point. -/

namespace ZilberPink.BraidTwist

open Set Function Matrix Coordinates Module
noncomputable section

open AffineLine PathCover Energy.Characters Legendre Filter unitInterval
open scoped Topology

def up (a : ℂ) : Mat 2 := !![1,a;0,1]
def down (a : ℂ) : Mat 2 := !![1,0;a,1]

def h : ℂ := 2 * (unit:ℂ)

theorem hsq : h^2 = 4 := by
  unfold h
  rw [unit_cast]
  rcases translation_integral with hu | hu <;> norm_num [hu]

theorem sheet_right (s : ℤ) : rep (Patch.sheet s .right) = !![-(s:ℂ),-1;1,0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rep,Patch.sheet]

theorem sheet_inv_right (s : ℤ) : rep (Patch.sheet s .right)⁻¹ = !![0,1;-1,-(s:ℂ)] := by
  change ((Patch.sheet s .right)⁻¹ : Patch.G).val.map _ = _
  rw [Matrix.SpecialLinearGroup.coe_inv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Patch.sheet,Matrix.adjugate_fin_two]

theorem shear (b : Bool) :
    rep (Patch.sheet (-unit) .right *
      ((Patch.sheet (-unit) (if b then .middle else .left))⁻¹ * Patch.sheet unit (if b then .middle else .left)) *
        (Patch.sheet unit .right)⁻¹) = if b then up h else -down h := by
  rw [map_mul,map_mul,sheet_right,sheet_inv_right]
  change _ * Patch.travel _ * _ = _
  cases b
  · simp only [Bool.false_eq_true,↓reduceIte,Patch.left_travel]
    unfold h
    rw [Int.cast_neg,unit_cast]
    rcases translation_integral with h | h <;> rw [h] <;>
      ext i j <;> fin_cases i <;> fin_cases j <;> norm_num [down,Matrix.mul_apply,Fin.sum_univ_two]
  simp only [↓reduceIte,Patch.middle_travel,mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [up,h,Matrix.mul_apply,Fin.sum_univ_two,two_mul]

end
end ZilberPink.BraidTwist
