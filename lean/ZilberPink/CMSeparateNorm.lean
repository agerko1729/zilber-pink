import ZilberPink.CMClassPoints

/-!
# A lower bound for an integral quadratic test

At a point of discriminant $-m$ the leading coefficient times
any integral quadratic polynomial belongs to $\mathbb Z z+\mathbb Z$.
Its nonzero values have a uniform lower bound when the imaginary
part of $z$ is bounded below.
-/

namespace ZilberPink.Legendre.CM

open UpperHalfPlane MatrixGroups
noncomputable section

variable {z : ℂ} {m : ℕ} {a b c : ℤ}

theorem Equation.sqrt_eq (h : Equation m z a b c) : Real.sqrt m = 2*(a:ℝ)*z.im := by
  have he := (eq_div_iff (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0)
    (Int.cast_ne_zero.mpr h.pos.ne'))).mp h.eq_root
  have hi := congrArg Complex.im he
  simp [Complex.mul_im,Complex.mul_re] at hi
  linarith only [hi]

private theorem one_le_abs {b : ℤ} (hb : b ≠ 0) : 1 ≤ |(b : ℝ)| := by
  rw [← Int.cast_abs]
  exact_mod_cast (show 1 ≤ |b| by have := abs_pos.mpr hb; omega)

private theorem lattice_lower {u v : ℤ} (hz : 0 < z.im) (h : (u:ℂ)*z+v ≠ 0) :
    min z.im 1 ≤ ‖(u:ℂ)*z+v‖ := by
  by_cases hu : u = 0
  · have hv : v ≠ 0 := by simpa [hu] using h
    simpa only [hu,Int.cast_zero,zero_mul,zero_add,Complex.norm_intCast] using
      (min_le_right z.im 1).trans (one_le_abs hv)
  calc
    _ ≤ z.im := min_le_left _ _
    _ ≤ |(u:ℝ)| * z.im := le_mul_of_one_le_left hz.le (one_le_abs hu)
    _ = |((u:ℂ)*z+v).im| := by simp [Complex.mul_im,abs_mul,abs_of_pos hz]
    _ ≤ _ := Complex.abs_im_le_norm _

def quad (a b c : ℤ) (z : ℂ) : ℂ := (a:ℂ)*z^2+b*z+c

theorem analytic_quad (a b c : ℤ) (z : ℂ) : AnalyticAt ℂ (quad a b c) z :=
  ((analyticAt_const.mul (analyticAt_id.pow 2)).add (analyticAt_const.mul analyticAt_id)).add analyticAt_const

theorem Equation.quad_ne (h : Equation m z a b c) {w : ℂ} (hw : 0 < w.im) (he : w ≠ z) :
    quad a b c w ≠ 0 := by
  intro hz
  have h' : Equation m w a b c := ⟨hw,h.pos,hz,h.discr⟩
  exact he (h'.eq_root.trans h.eq_root.symm)

theorem quad_lower (hz : z ∈ Points m) (h : quad a b c z ≠ 0) :
    2*z.im*min z.im 1 ≤ Real.sqrt m * ‖quad a b c z‖ := by
  obtain ⟨d,e,f,hr⟩ := hz
  have he : (d:ℂ)*quad a b c z = (↑(d*b-a*e):ℂ)*z+↑(d*c-a*f) := by
    unfold quad
    push_cast
    linear_combination (a:ℂ)*hr.root
  have hn : (d:ℂ)*quad a b c z ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hr.pos.ne') h
  have hb := lattice_lower hr.upper (he ▸ hn)
  rw [← he,norm_mul,Complex.norm_intCast,abs_of_pos (Int.cast_pos.mpr hr.pos)] at hb
  calc
    _ ≤ 2*z.im*((d:ℝ)*‖quad a b c z‖) := mul_le_mul_of_nonneg_left hb (mul_nonneg (by norm_num) hr.upper.le)
    _ = _ := by rw [hr.sqrt_eq]; ring

end
end ZilberPink.Legendre.CM
