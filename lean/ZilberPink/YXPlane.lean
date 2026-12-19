import Mathlib.Analysis.Complex.Basic

/-!
# Coordinates for two opposite systems of vertical cuts
-/

namespace ZilberPink.Energy.Cut

open Set

structure Axis where
  a : ℂ
  unit : ‖a‖ = 1

namespace Axis

variable (A : Axis)

def x (z : ℂ) : ℝ := (A.a * z).re

def y (z : ℂ) : ℝ := (A.a * z).im

noncomputable def point (x y : ℝ) : ℂ := A.a⁻¹ * ((x : ℂ) + (y : ℂ) * Complex.I)

theorem ne : A.a ≠ 0 := norm_ne_zero_iff.mp (A.unit.trans_ne one_ne_zero)

theorem continuous_x : Continuous A.x := by unfold x; fun_prop

theorem continuous_y : Continuous A.y := by unfold y; fun_prop

theorem continuous_point {B : Type*} [TopologicalSpace B] {f g : B → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun z => A.point (f z) (g z)) := by
  unfold point
  fun_prop

@[simp] theorem x_point (a b : ℝ) : A.x (A.point a b) = a := by
  unfold x point
  rw [← mul_assoc, mul_inv_cancel₀ A.ne, one_mul]
  simp

@[simp] theorem y_point (a b : ℝ) : A.y (A.point a b) = b := by
  unfold y point
  rw [← mul_assoc, mul_inv_cancel₀ A.ne, one_mul]
  simp

@[simp] theorem point_xy (z : ℂ) : A.point (A.x z) (A.y z) = z := by
  unfold point x y
  rw [Complex.re_add_im, ← mul_assoc, inv_mul_cancel₀ A.ne, one_mul]

theorem norm_rotate (z : ℂ) : ‖A.a * z‖ = ‖z‖ := by rw [norm_mul, A.unit, one_mul]

theorem abs_x (z : ℂ) : |A.x z| ≤ ‖z‖ := (Complex.abs_re_le_norm _).trans_eq (A.norm_rotate z)

theorem abs_y (z : ℂ) : |A.y z| ≤ ‖z‖ := (Complex.abs_im_le_norm _).trans_eq (A.norm_rotate z)

theorem dx (u v : ℂ) : |A.x u - A.x v| ≤ dist u v := by
  simpa only [x, mul_sub, Complex.sub_re, dist_eq_norm] using A.abs_x (u - v)

theorem dy (u v : ℂ) : |A.y u - A.y v| ≤ dist u v := by
  simpa only [y, mul_sub, Complex.sub_im, dist_eq_norm] using A.abs_y (u - v)

theorem upper (u v : ℂ) : dist u v ≤ |A.x u - A.x v| + |A.y u - A.y v| := by
  rw [dist_eq_norm, ← A.norm_rotate, mul_sub]
  exact Complex.norm_le_abs_re_add_abs_im _

end Axis
end ZilberPink.Energy.Cut
