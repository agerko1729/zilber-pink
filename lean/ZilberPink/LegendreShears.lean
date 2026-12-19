import ZilberPink.LegendreTravel

/-!
# The two nontrivial crossing matrices are transvections
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}

namespace Patch

theorem middle_travel : middle.travel = 1 := by
  simp [travel,sheet]

theorem left_travel : left.travel = !![1,2*(unit:ℂ);0,1] := by
  simp only [travel,Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sheet,Matrix.adjugate_fin_two,two_mul]

theorem right_travel : right.travel = !![1,0;2*(unit:ℂ),1] := by
  simp only [travel,Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sheet,Matrix.adjugate_fin_two,two_mul]

theorem twice_unit_ne : 2*(unit:ℂ) ≠ 0 := by
  rw [unit_cast]
  rcases translation_integral with h | h <;> norm_num [h]

theorem left_unipotent : left.travel ≠ 1 ∧ (left.travel-1)^2 = 0 := by
  rw [left_travel]
  constructor
  · intro he
    apply twice_unit_ne
    simpa using congrArg (fun A : Mat 2 => A 0 1) he
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pow_two,Matrix.mul_apply,Fin.sum_univ_two]

theorem right_unipotent : right.travel ≠ 1 ∧ (right.travel-1)^2 = 0 := by
  rw [right_travel]
  constructor
  · intro he
    apply twice_unit_ne
    simpa using congrArg (fun A : Mat 2 => A 1 0) he
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pow_two,Matrix.mul_apply,Fin.sum_univ_two]

end Patch
end
end ZilberPink.Legendre
