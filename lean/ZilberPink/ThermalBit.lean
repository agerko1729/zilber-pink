import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

namespace ZilberPink.Thermal

open Set Function Filter
open scoped Topology
noncomputable section

abbrev Bit := Fin 2

def sign : Matrix Bit Bit ℤ := !![1,1;1,-1]

def phase (a b c : Bit) : ℚ := (sign c a * sign c b : ℤ) / (2:ℚ)

theorem smith :
    ∃ U V W Y : Matrix Bit Bit ℤ, U * V = 1 ∧ V * U = 1 ∧ W * Y = 1 ∧ Y * W = 1 ∧
      U * sign * W = !![1,0;0,2] := by
  refine ⟨!![1,0;1,-1],!![1,0;1,-1],!![1,-1;0,1],!![1,1;0,1],?_⟩
  repeat' constructor
  all_goals ext i j; fin_cases i <;> fin_cases j <;> norm_num [sign,Matrix.mul_apply,Fin.sum_univ_two]

theorem recover (a b t : Bit) :
    ∑ c, phase a b c * (sign c t:ℚ) = if t = a+b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases t <;> norm_num [phase,sign,Fin.sum_univ_two,Fin.add_def]

theorem swap_indices (a b : Bit) : a + (a+b) = b ∧ b + (a+b) = a := by
  fin_cases a <;> fin_cases b <;> decide

theorem abs_phase (a b c : Bit) : |phase a b c| = 1/2 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> norm_num [phase,sign]

theorem norm_phase (a b c : Bit) : ‖(phase a b c:ℂ)‖ = 1/2 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> norm_num [phase,sign,norm_div]

theorem phase_norm_sq {I : Type} [Fintype I] (A : I → ℂ) (l r : I → Bit) :
    (∑ i, ∑ c, ‖(phase (l i) (r i) c:ℂ) * A i‖^2) = (∑ i, ‖A i‖^2) / 2 := by
  rw [div_eq_mul_inv,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_two]
  simp only [norm_mul,norm_phase]
  ring

def soft (g τ : ℝ) := g/2 * Real.log (1 + Real.exp (-2 * (τ * Real.log 2/g)))

theorem soft_value (g τ : ℝ) (hg : 0 < g) :
    2 * soft g τ + τ * Real.log 2 = g * Real.log 2 + g * Real.log (Real.cosh (τ * Real.log 2/g)) := by
  let x := τ * Real.log 2/g
  have he : 1 + Real.exp (-2*x) = 2 * Real.exp (-x) * Real.cosh x := by
    rw [Real.cosh_eq,show -2*x = -x+ -x by ring,Real.exp_add,Real.exp_neg]
    field_simp
  unfold soft
  rw [he,Real.log_mul (by positivity) (Real.cosh_pos _).ne',Real.log_mul (by norm_num) (Real.exp_ne_zero _),
    Real.log_exp]
  have hx : g*x = τ*Real.log 2 := mul_div_cancel₀ _ hg.ne'
  linear_combination -hx

theorem loss_le (g τ d : ℝ) (hg : 0 < g) (hd : 0 ≤ d) :
    g * (d/Real.log 2) * Real.log (Real.cosh (τ*Real.log 2/g)) ≤
      Real.log 2/(2*g)*τ^2*d := by
  have hl : 0 < Real.log 2 := by positivity
  have he := Real.log_le_log (Real.cosh_pos (τ*Real.log 2/g)) (Real.cosh_le_exp_half_sq _)
  rw [Real.log_exp] at he
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq ?_
  field_simp

end
end ZilberPink.Thermal
