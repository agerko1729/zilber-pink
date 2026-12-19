import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith

/-!
# Legendre's complete elliptic integral on a slit plane
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

def domain : Set ℂ := {z | 1-z ∈ Complex.slitPlane}

theorem mem_domain {z : ℂ} : z ∈ domain ↔ z.re < 1 ∨ z.im ≠ 0 := by
  simp [domain,Complex.mem_slitPlane_iff]

theorem open_domain : IsOpen domain := by
  rw [show domain = {z | z.re < 1} ∪ {z | z.im ≠ 0} from Set.ext fun _ => mem_domain]
  exact (isOpen_lt Complex.continuous_re continuous_const).union
    (isOpen_ne_fun Complex.continuous_im continuous_const)

def rad (z : ℂ) (t : ℝ) := 1-z*(Real.sin t:ℂ)^2
def kernel (z : ℂ) (t : ℝ) := (Complex.sqrt (rad z t))⁻¹

/-- The argument z is the parameter, equal to the square of the modulus. -/
def K (z : ℂ) := ∫ t in (0:ℝ)..(Real.pi/2), kernel z t

theorem rad_re (z : ℂ) (t : ℝ) : (rad z t).re = 1-z.re * Real.sin t ^ 2 := by
  rw [rad,← Complex.ofReal_pow]
  simp only [Complex.sub_re,Complex.one_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

theorem rad_im (z : ℂ) (t : ℝ) : (rad z t).im = -(z.im * Real.sin t ^ 2) := by
  rw [rad,← Complex.ofReal_pow]
  simp only [Complex.sub_im,Complex.one_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add,zero_sub]

theorem rad_mem {z : ℂ} (h : z ∈ domain) (t : ℝ) : rad z t ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  rw [rad_re,rad_im]
  by_cases he : Real.sin t = 0
  · simp [he]
  rcases mem_domain.mp h with hz | hz
  · left
    have hu : Real.sin t ^ 2 ≤ 1 := by
      linarith only [Real.sin_sq_add_cos_sq t,sq_nonneg (Real.cos t)]
    have hp := mul_lt_mul_of_pos_right hz (sq_pos_of_ne_zero he)
    linarith only [hp,hu]
  exact Or.inr (neg_ne_zero.mpr (mul_ne_zero hz (pow_ne_zero _ he)))
end
end ZilberPink.Legendre
