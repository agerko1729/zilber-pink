import ZilberPink.ZECircle
import ZilberPink.YPPlane
import ZilberPink.YXConnected
import ZilberPink.YXVertical

/-!
# Two vertical cuts for the plane with punctures zero and one
-/

namespace ZilberPink.Fricke

open Set PathCover Energy.Hermitian Energy.Cut
noncomputable section

def points : Finset ℂ := {0,1}
def axis : Axis := ⟨1,norm_one⟩

@[simp] theorem axis_x (u) : axis.x u = u.re := by simp [Axis.x,axis]
@[simp] theorem axis_y (u) : axis.y u = u.im := by simp [Axis.y,axis]

theorem safe {u : ℂ} (hu : u ∈ (points : Set ℂ)ᶜ) (s : ℝ) (hs : s ≠ 0) (hi : 0 ≤ s*u.im) :
    u ∈ axis.safe points s := by
  intro p hp
  have he : p.im = 0 := by simp [points] at hp; rcases hp with rfl | rfl <;> simp
  simp only [axis_x,axis_y,he,mul_zero]
  by_cases hn : u.re = p.re
  · refine .inr (lt_of_le_of_ne hi ?_)
    intro hk
    have ht := (mul_eq_zero.mp hk.symm).resolve_left hs
    exact hu ((Complex.ext hn (ht.trans he.symm)).symm ▸ hp)
  exact .inl hn

variable (p : ℝ) {r : ℝ} (hr : 0 < r)

private theorem circle_im (t : ℝ) :
    (around p r t).im = r * Real.cos (2*Real.pi*t) := by
  rw [around,Complex.add_im,Complex.mul_im,Complex.exp_ofReal_mul_I_re]
  simp

theorem circle_left : (around p r (1/4)).re = p-r := by
  have h := EndAngle.around_re p r (1/4)
  rw [show 2*Real.pi*(1/4) = Real.pi/2 by ring,Real.sin_pi_div_two,Complex.sub_re,
    Complex.ofReal_re,mul_one] at h
  linarith

theorem circle_right : (around p r (3/4)).re = p+r := by
  have h := EndAngle.around_re p r (3/4)
  rw [show 2*Real.pi*(3/4) = Real.pi/2+Real.pi by ring,Real.sin_add_pi,Real.sin_pi_div_two,
    Complex.sub_re,Complex.ofReal_re] at h
  linarith

include hr

theorem circle_upper {t : ℝ} (ht : t ∈ Icc 0 1) (ht' : t ≤ 1/4 ∨ 3/4 ≤ t) :
    0 ≤ (around p r t).im := by
  rw [circle_im]
  apply mul_nonneg hr.le
  rcases ht' with hl | hl
  · apply Real.cos_nonneg_of_mem_Icc
    constructor <;> nlinarith [ht.1,Real.pi_pos]
  rw [← Real.cos_sub_two_pi]
  apply Real.cos_nonneg_of_mem_Icc
  constructor <;> nlinarith [ht.2,Real.pi_pos]

theorem circle_lower {t : ℝ} (ht : t ∈ Icc (1/4) (3/4)) :
    (around p r t).im ≤ 0 := by
  rw [circle_im]
  apply mul_nonpos_of_nonneg_of_nonpos hr.le
  apply Real.cos_nonpos_of_pi_div_two_le_of_le <;> nlinarith [ht.1,ht.2,Real.pi_pos]

end
end ZilberPink.Fricke
