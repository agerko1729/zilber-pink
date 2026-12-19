import ZilberPink.LegendreTranslation

/-!
# Order three forces the translation to be integral
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

def R (z : ℂ) : ℂ := S (T z)

variable {z : ℂ}

theorem R_upper (h : 0 < z.im) : 0 < (R z).im := by
  rw [R,S_im]
  exact neg_pos.mpr (T_neg h)

theorem R_unit (h : 0 < z.im) : R z * (1-z) = 1 := by
  unfold R S T
  field_simp [sub_ne_zero.mpr (nonreal_ne_one h.ne')]
  ring

theorem R_three (h : 0 < z.im) : R (R (R z)) = z := by
  have a := R_unit h
  have b := R_unit (R_upper h)
  have c := R_unit (R_upper (R_upper h))
  have he : R (R z) * z = z - 1 := by
    linear_combination -(1-z)*b - R (R z)*a
  linear_combination z*c + R (R (R z))*he

theorem tau_R (h : 0 < z.im) : tau (R z) * (tau z + translation) = -1 := by
  have he : tau z + translation = tau (T z) := by rw [← delta_upper h,delta];ring
  rw [he,R,tau_S (cut_nonreal (T_im_ne h.ne')),div_mul_cancel₀ _ (tau_ne (cut_nonreal (T_im_ne h.ne')))]

theorem translation_relation (h : 0 < z.im) :
    (translation^2-1) * (tau z ^ 2 + translation*tau z + 1) = 0 := by
  have a := tau_R h
  have b := tau_R (R_upper h)
  have c := tau_R (R_upper (R_upper h))
  rw [R_three h] at c
  have he : tau (R (R z)) * (translation * tau z + translation^2 - 1) + (tau z + translation) = 0 := by
    linear_combination (tau z + translation)*b - tau (R (R z))*a
  linear_combination (translation*tau z+translation^2-1)*c - tau z*he
end
end ZilberPink.Legendre
