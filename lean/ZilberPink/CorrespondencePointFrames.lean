import ZilberPink.CorrespondencePointLie
import ZilberPink.TransvectionBlock
import ZilberPink.MTFiltration
import ZilberPink.HodgeGrading

/-!
# Coordinates for the two Hodge filtrations
-/

namespace ZilberPink.Legendre.Coupled

open Coordinates HodgeSum UpperCharts
noncomputable section

abbrev rot (S : Mat 2) : Mat 2 →ₗ[ℂ] Mat 2 := sandwich S S⁻¹
abbrev unrot (S : Mat 2) : Mat 2 →ₗ[ℂ] Mat 2 := sandwich S⁻¹ S

variable {S R : Mat 2}

theorem rot_unrot (hS : S.det ≠ 0) (T : Mat 2) : rot S (unrot S T) = T := by
  change S * (S⁻¹*T*S) * S⁻¹ = T
  have he := S.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hS)
  rw [← mul_assoc, ← mul_assoc, he, one_mul,mul_assoc,he,mul_one]

theorem unrot_rot (hS : S.det ≠ 0) (T : Mat 2) : unrot S (rot S T) = T := by
  change S⁻¹ * (S*T*S⁻¹) * S = T
  have he := S.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hS)
  rw [← mul_assoc, ← mul_assoc, he, one_mul,mul_assoc,he,mul_one]

theorem rot_mul (hS : S.det ≠ 0) (T U : Mat 2) : rot S (T*U) = rot S T * rot S U := by
  change S*(T*U)*S⁻¹ = S*T*S⁻¹ * (S*U*S⁻¹)
  simp only [mul_assoc, ← mul_assoc S⁻¹ S, S.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hS),one_mul]

theorem rot_free (hS : S.det ≠ 0) (T : Mat 2) : rot S (freePart T) = freePart (rot S T) := by
  have he : (rot S T).trace = T.trace := by
    change (S*T*S⁻¹).trace = T.trace
    rw [Matrix.trace_mul_comm,← mul_assoc, S.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hS),one_mul]
  have ho : rot S 1 = 1 := by
    change S*1*S⁻¹ = 1
    rw [mul_one,S.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hS)]
  simp [freePart,ho,he]

theorem lower_iff (hS : S.det ≠ 0) (T : Mat 2) :
    T ∈ parabolicSpace label S ↔ unrot S T 1 0 = 0 := by
  change T ∈ parabolic label S ↔ _
  rw [← endFiltration_zero,mem_endFiltration_iff hS]
  constructor
  · exact fun h => h 1 0 (by simp [label])
  intro h i j hij
  fin_cases i <;> fin_cases j <;> simp [label] at hij
  exact h

theorem pair_grade (hS : S.det ≠ 0) (hR : R.det ≠ 0) :
    grade 1 (Fin.append label label) (block S R) = block (rot S (D (-1))) (rot R (D (-1))) := by
  let a := Fin.append label label
  have he : Matrix.diagonal (fun i => ((2*a i-1:ℤ):ℂ)) = block (D (-1)) (D (-1)) := by
    ext i j
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [block_ll,block_lr,block_rl,block_rr,Matrix.diagonal_apply,a,
        Fin.append_left,Fin.append_right,Fin.ext_iff]
    all_goals rename_i i j
    all_goals fin_cases i <;> fin_cases j <;> norm_num [label,D]
  unfold grade
  rw [he,block_inv hS hR,block_mul,block_mul]
  rfl

end
end ZilberPink.Legendre.Coupled
