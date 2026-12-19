import ZilberPink.SchottkyLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Lifting a disk map through the hyperbolic cosine

A logarithm divided by two pi times the imaginary unit
omits every integer. In particular it omits the two
branch values of the hyperbolic cosine.
-/

namespace ZilberPink.Schottky

open Metric

noncomputable def turn : ℂ := 2 * (Real.pi : ℂ) * Complex.I

theorem turn_ne_zero : turn ≠ 0 := by simp [turn,Real.pi_ne_zero]

theorem norm_turn : ‖turn‖ = 2 * Real.pi := by
  norm_num [turn,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]

theorem exp_turn_mul (k : ℤ) : Complex.exp (turn * (k : ℂ)) = 1 := by
  rw [mul_comm]
  exact Complex.exp_int_mul_two_pi_mul_I k

theorem exists_lift {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (h₀ : ∀ z ∈ ball (0:ℂ) 1, f z ≠ 0) (h₁ : ∀ z ∈ ball (0:ℂ) 1, f z ≠ 1) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball 0 1) ∧
      turn * Complex.cosh (h 0) = Complex.log (f 0) ∧
      ∀ z ∈ ball (0:ℂ) 1, Complex.exp (turn * Complex.cosh (h z)) = f z := by
  obtain ⟨g,hg,hga,he⟩ := exists_log zero_lt_one hf h₀
  let u := fun z => g z / turn
  have hu : DifferentiableOn ℂ u (ball 0 1) := hg.div_const turn
  have hu' (z) : turn * u z = g z := mul_div_cancel₀ _ turn_ne_zero
  have hn (z) (hz : z ∈ ball (0:ℂ) 1) (k : ℤ) : u z ≠ (k : ℂ) := by
    intro hk
    apply h₁ z hz
    rw [← he z hz,← hu' z,hk,exp_turn_mul]
  have hd (z) (hz : z ∈ ball (0:ℂ) 1) : u z ^ 2 - 1 ≠ 0 := by
    rw [show u z ^ 2 - 1 = (u z - 1) * (u z - (-1)) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr (by simpa using hn z hz 1))
      (sub_ne_zero.mpr (by simpa using hn z hz (-1)))
  obtain ⟨a,ha,hea⟩ := exists_sqrt zero_lt_one ((hu.pow 2).sub_const 1) hd
  have hmul (z) (hz : z ∈ ball (0:ℂ) 1) : (u z + a z) * (u z - a z) = 1 := by
    have hh : a z ^ 2 = u z ^ 2 - 1 := hea z hz
    linear_combination -hh
  have hv (z) (hz : z ∈ ball (0:ℂ) 1) : u z + a z ≠ 0 := by
    intro h
    have hm := hmul z hz
    rw [h,zero_mul] at hm
    exact zero_ne_one hm
  obtain ⟨h,hh,_,heh⟩ := exists_log zero_lt_one (hu.add ha) hv
  have heq (z) (hz : z ∈ ball (0:ℂ) 1) : turn * Complex.cosh (h z) = g z := by
    have ht : Complex.exp (h z) = u z + a z := heh z hz
    have hm : (u z + a z)⁻¹ = u z - a z := by
      calc
        _ = (u z + a z)⁻¹ * ((u z + a z) * (u z - a z)) := by rw [hmul z hz,mul_one]
        _ = _ := by rw [← mul_assoc,inv_mul_cancel₀ (hv z hz),one_mul]
    rw [← hu' z,Complex.cosh,Complex.exp_neg,ht,hm]
    ring
  exact ⟨h,hh,(heq 0 (mem_ball_self zero_lt_one)).trans hga,fun z hz => by rw [heq z hz,he z hz]⟩

end ZilberPink.Schottky
