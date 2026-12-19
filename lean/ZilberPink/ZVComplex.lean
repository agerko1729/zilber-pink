import ZilberPink.ZVDilatation

/-!
# Real planar maps in complex coordinates

The complex-linear and conjugate-linear coefficients
give the dilatation bound used in energy comparison.
-/

namespace ZilberPink.Energy.Dilatation

open Complex

noncomputable section

variable (L : ℂ →L[ℝ] ℂ)

def linearCoeff : ℂ := (L 1 - I * L I) / 2

def antiCoeff : ℂ := (L 1 + I * L I) / 2

theorem decomposition (z : ℂ) : L z = linearCoeff L * z + antiCoeff L * star z := by
  have h : z.re • (1:ℂ) + z.im • I = z := by simpa only [real_smul,mul_one] using re_add_im z
  conv_lhs => rw [← h,map_add,map_smul,map_smul,real_smul,real_smul]
  unfold linearCoeff antiCoeff
  apply Complex.ext <;> simp [mul_re,mul_im] <;> ring

theorem det_coeff : L.det = ‖linearCoeff L‖^2 - ‖antiCoeff L‖^2 := by
  rw [det_eq,Complex.sq_norm,Complex.sq_norm]
  simp [wedge,linearCoeff,antiCoeff,Complex.normSq_apply,mul_re,mul_im]
  ring

theorem opNorm_le_coeff : ‖L‖ ≤ ‖linearCoeff L‖ + ‖antiCoeff L‖ := by
  refine L.opNorm_le_bound (add_nonneg (norm_nonneg _) (norm_nonneg _)) fun z => ?_
  rw [decomposition]
  simpa only [norm_mul,norm_star,add_mul] using norm_add_le (linearCoeff L * z) (antiCoeff L * star z)

theorem beltrami {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) (h : ‖antiCoeff L‖ ≤ t * ‖linearCoeff L‖) :
    ‖L‖^2 ≤ ((1+t)/(1-t)) * |L.det| := by
  let a := ‖linearCoeff L‖
  let b := ‖antiCoeff L‖
  have hp : 0 < 1-t := sub_pos.mpr ht'
  have he : (a+b)*(1-t) ≤ (1+t)*(a-b) := by change b ≤ t*a at h; linarith
  calc
    _ ≤ (a+b)^2 := pow_le_pow_left₀ (norm_nonneg _) (opNorm_le_coeff L) _
    _ ≤ ((1+t)/(1-t))*L.det := by
      rw [det_coeff,div_mul_eq_mul_div,le_div_iff₀ hp]
      change (a+b)^2*(1-t) ≤ (1+t)*(a^2-b^2)
      nlinarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ a+b from add_nonneg (norm_nonneg _) (norm_nonneg _))]
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_abs_self _) (div_nonneg (by linarith) hp.le)

end
end ZilberPink.Energy.Dilatation
