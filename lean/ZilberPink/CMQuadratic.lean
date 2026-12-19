import ZilberPink.UpperChartsQuadratic

/-!
# An integral quadratic equation with negative discriminant
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

namespace CM

open Coordinates.UpperCharts

theorem integral_quadratic {z : ℂ} (hz : 0 < z.im) (hq : QuadraticSlope z) :
    ∃ d a b : ℤ, 0 < d ∧ (d : ℂ)*z^2 = a*z+b ∧ a^2+4*d*b < 0 := by
  obtain ⟨α,β,he⟩ := hq
  let d : ℤ := (α.den : ℤ) * β.den
  let a : ℤ := α.num * β.den
  let b : ℤ := β.num * α.den
  have hd : 0 < d := mul_pos (Nat.cast_pos.mpr α.pos) (Nat.cast_pos.mpr β.pos)
  have hh : (d : ℂ) * z^2 = a*z+b := by
    have ha : (α.den : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr α.pos.ne'
    have hb : (β.den : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr β.pos.ne'
    rw [he,Rat.cast_def,Rat.cast_def]
    dsimp only [a,b,d]
    push_cast
    field_simp
  refine ⟨d,a,b,hd,hh,?_⟩
  let u : ℂ := 2*d*z-a
  have hu : 0 < u.im := by
    have hd' : (0 : ℝ) < d := Int.cast_pos.mpr hd
    simp only [u,Complex.sub_im,Complex.mul_im,Complex.mul_re]
    simpa using mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hd') hz
  have heq : u*u = (↑(a^2+4*d*b : ℤ) : ℂ) := by
    unfold u
    push_cast
    linear_combination 4 * (d : ℂ) * hh
  have hi := congrArg Complex.im heq
  simp only [Complex.mul_im,Complex.intCast_im] at hi
  have hr : u.re = 0 := by
    have : u.re * u.im = 0 := by linarith only [hi]
    exact (mul_eq_zero.mp this).resolve_right hu.ne'
  have hv := congrArg Complex.re heq
  simp only [Complex.mul_re,hr,zero_mul,zero_sub,Complex.intCast_re] at hv
  exact Int.cast_lt_zero.mp (hv ▸ neg_neg_of_pos (mul_pos hu hu))

end CM
end
end ZilberPink.Legendre
