import ZilberPink.MotionComplex

/-!
# Smooth velocity field and cancellation of the distance factors
-/

namespace ZilberPink.Energy.Motion

open Function Set Filter
open scoped Topology
noncomputable section

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] (p : ι ↪ ℂ)

variable (u : ι → ℂ)

def slope := interpolate p (secant p u)
def fit (i : ι) (x : ℂ) := u i + slope p u x * (x-p i)
def field (x : ℂ) := ∑ i, weight p i x • fit p u i x

theorem smooth_fit (i : ι) : ContDiff ℝ 1 (fit p u i) :=
  contDiff_const.add ((smooth_interpolate p _).mul (contDiff_id.sub contDiff_const))

theorem smooth_field : ContDiff ℝ 1 (field p u) :=
  ContDiff.sum fun i _ => (smooth_weight p i).smul (smooth_fit p u i)

theorem field_center (i : ι) : field p u (p i) = u i := by
  simp [field,weight_center,fit,Finset.sum_add_distrib]

omit [Nonempty ι] in
theorem fit_sub (i j : ι) (h : i ≠ j) (x : ℂ) :
    fit p u i x - fit p u j x = (secant p u ⟨(i,j),h⟩ - slope p u x) * (p i-p j) := by
  simp only [secant,fit,sub_mul,div_mul_cancel₀ _ (sub_ne_zero.mpr (p.injective.ne h))]
  ring

variable (hs : Consistent p (secant p u)) {x : ℂ} (hx : x ∉ range p)
include hs hx

theorem fit_le (i j : ι) (he : sq p j x ≤ sq p i x) :
    ‖fit p u i x - fit p u j x‖ ≤ 2 * cost ι * sq p i x / radius p x := by
  have hc : 0 ≤ cost ι := by unfold cost; positivity
  apply (le_div_iff₀ (radius_pos p hx)).mpr
  by_cases h : i = j
  · rw [h,sub_self,norm_zero,zero_mul]
    exact mul_nonneg (mul_nonneg (by norm_num) hc) (sq_pos p j hx).le
  let a : Pair ι := ⟨(i,j),h⟩
  rw [fit_sub p u i j h,norm_mul,norm_sub_rev,← dist_eq_norm (p i) (p j),mul_assoc]
  calc
    _ ≤ (cost ι * penalty p a x) * (length p a * radius p x) :=
      mul_le_mul_of_nonneg_right (interpolate_close p _ hs hx a) (mul_pos (length_pos p a) (radius_pos p hx)).le
    _ = cost ι * (sq p i x + sq p j x) := by rw [mul_assoc,penalty_mul p a hx]; rfl
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left he hc]

theorem derivative_fit_error (i j : ι) (he : sq p j x ≤ sq p i x) (v : ℂ) (hv : ‖v‖ ≤ 1) :
    ‖(fderiv ℝ (weight p i) x v) • (fit p u i x-fit p u j x)‖ ≤ 8 * cost ι := by
  rw [norm_smul,Real.norm_eq_abs]
  apply (mul_le_mul ((weight_rel p hx i).bound v hv) (fit_le p u hs hx i j he)
    (norm_nonneg _) (mul_nonneg (div_nonneg (by norm_num) (radius_pos p hx).le) (weight_nonneg ..))).trans_eq
  have h := weight_mul_sq p i x
  rw [← pow_radius] at h
  field_simp [(radius_pos p hx).ne']
  linear_combination 8 * cost ι * h

end
end ZilberPink.Energy.Motion
