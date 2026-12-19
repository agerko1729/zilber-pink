import ZilberPink.SchottkyLift
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The omitted values after lifting a disk map

Every complex number lies within distance ten of a point
whose hyperbolic cosine is an integer.
-/

namespace ZilberPink.Schottky

open Set

private theorem integer_cosh_nonneg {x : ℝ} (hx : 0 ≤ x) :
    ∃ (y : ℝ) (k : ℤ), |x - y| ≤ 2 ∧ Real.cosh y = k := by
  have hs : (2:ℝ) ≤ Real.sinh 2 := Real.self_le_sinh_iff.mpr (by norm_num)
  have hc : 2 ≤ Real.cosh 2 := by nlinarith [Real.one_le_cosh 2,Real.cosh_sq 2]
  have hh : Real.cosh x + 1 ≤ Real.cosh (x + 2) := by
    rw [Real.cosh_add]
    have ht := mul_le_mul_of_nonneg_left hc (Real.cosh_pos x).le
    have hu := mul_nonneg (Real.sinh_nonneg_iff.mpr hx) (show 0 ≤ Real.sinh 2 by linarith)
    linarith [Real.one_le_cosh x]
  let k : ℤ := ⌈Real.cosh x⌉
  have hk : (k : ℝ) ∈ Icc (Real.cosh x) (Real.cosh (x+2)) :=
    ⟨Int.le_ceil _,(Int.ceil_lt_add_one _).le.trans hh⟩
  obtain ⟨y,hy,he⟩ := intermediate_value_Icc (show x ≤ x+2 by linarith) Real.continuous_cosh.continuousOn hk
  exact ⟨y,k,abs_le.mpr ⟨by linarith [hy.2],by linarith [hy.1]⟩,he⟩

private theorem integer_cosh (x : ℝ) :
    ∃ (y : ℝ) (k : ℤ), |x - y| ≤ 2 ∧ Real.cosh y = k := by
  rcases le_total 0 x with hx | hx
  · exact integer_cosh_nonneg hx
  obtain ⟨y,k,hy,he⟩ := integer_cosh_nonneg (neg_nonneg.mpr hx)
  refine ⟨-y,k,?_,by rwa [Real.cosh_neg]⟩
  rw [show x - -y = -(-x - y) by ring,abs_neg]
  exact hy

theorem exists_nearby_integer_cosh (z : ℂ) :
    ∃ (b : ℂ) (k : ℤ), ‖z-b‖ ≤ 10 ∧ Complex.cosh b = k := by
  obtain ⟨y,k,hy,hk⟩ := integer_cosh z.re
  let m : ℤ := ⌊z.im / (2*Real.pi)⌋
  have hp : 0 < 2*Real.pi := by positivity
  have hl : (m:ℝ) * (2*Real.pi) ≤ z.im := (le_div_iff₀ hp).mp (Int.floor_le _)
  have hu : z.im < ((m:ℝ)+1) * (2*Real.pi) := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one _)
  have hm : |z.im - (m:ℝ) * (2*Real.pi)| ≤ 8 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hl)]
    linarith [Real.pi_lt_four]
  let b := (y:ℂ) + (m:ℂ) * turn
  refine ⟨b,k,?_,?_⟩
  · have hb := Complex.norm_le_abs_re_add_abs_im (z-b)
    have hr : (z-b).re = z.re - y := by simp [b,turn,Complex.mul_re,Complex.mul_im]
    have hi : (z-b).im = z.im - (m:ℝ) * (2*Real.pi) := by simp [b,turn,Complex.mul_re,Complex.mul_im]
    rw [hr,hi] at hb
    linarith
  · have hh : Complex.cosh b = Complex.cosh y := Complex.cosh_periodic.int_mul m y
    rw [hh,← Complex.ofReal_cosh,hk]
    norm_cast

end ZilberPink.Schottky
