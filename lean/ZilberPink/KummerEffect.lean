import ZilberPink.KummerMajorant

/-!
# Forcing a large second derivative

The added quadratic vanishes at the center and
dominates both the constant coefficient and the
second derivative of the rounding error.
-/

namespace ZilberPink.Precision.LineApprox

open Polynomial
noncomputable section

variable {t : ℂ} {A : ℝ} {m : ℕ} (h : Majorant (m+2) t A)
    {p : Polynomial ℂ} (hd : p.natDegree ≤ m+2) (hp : Bounds A 5 p)
include h hp

theorem perturbed_bounds :
    Bounds A 15 (p-C ((A^12:ℝ):ℂ)*lifted (quad t)) := by
  have hh : Bounds A 14 (-(C ((A^12:ℝ):ℂ)*lifted (quad t))) := by
    intro i
    rw [coeff_neg,norm_neg,coeff_C_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg h.pos.le _),show (14:ℕ)=12+2 by rfl,pow_add]
    exact mul_le_mul_of_nonneg_left (quad_bounds h i) (pow_nonneg h.pos.le _)
  rw [sub_eq_add_neg]
  exact (hp.mono h (by decide : 5 ≤ 14)).add h hh

include hd

private theorem negative_constant :
    ((p-C ((A^12:ℝ):ℂ)*lifted (quad t)).eval 0).re < 0 := by
  have h₀ : (lifted (quad t)).eval 0 = ((‖t‖^2:ℝ):ℂ) := by simp [lifted,quad]
  have h₁ := hp.eval h hd (x:=0) (by simp; positivity)
  have h₂ : A^10 ≤ A^12*‖t‖^2 := calc
    _ ≤ A^10*(A*‖t‖)^2 := le_mul_of_one_le_right (pow_nonneg h.pos.le _) (one_le_pow₀ h.away)
    _ = _ := by ring
  have h₃ : A^7 < A^10 := pow_lt_pow_right₀ (by linarith [h.large]) (by decide)
  rw [eval_sub,eval_mul,eval_C,h₀,← Complex.ofReal_mul,Complex.sub_re,Complex.ofReal_re]
  exact sub_neg.mpr (((Complex.re_le_norm _).trans h₁).trans_lt (h₃.trans_le h₂))

theorem large_second :
    1 ≤ ‖(p-C ((A^12:ℝ):ℂ)*lifted (quad t)).derivative.derivative.eval t‖ := by
  simp only [derivative_sub,derivative_C_mul,eval_sub,eval_mul,eval_C,quad_second]
  have hh := norm_sub_norm_le (((A^12:ℝ):ℂ)*2) (p.derivative.derivative.eval t)
  rw [norm_sub_rev, norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg h.pos.le _),
    show ‖(2:ℂ)‖=2 by norm_num] at hh
  have h₁ : A^9 ≤ A^12 := pow_le_pow_right₀ h.one (by decide)
  have h₂ : 1 ≤ A^12 := one_le_pow₀ h.one
  have h₃ : ‖p.derivative.derivative.eval t‖ ≤ A^9 := hp.second h hd
  linarith only [hh,h₁,h₂,h₃]

theorem perturb_effect {q : Polynomial ℤ} (he : poly q = p - C ((A^12:ℝ):ℂ)*lifted (quad t)) :
    Bounds A 15 (poly q) ∧ q.eval 0 < 0 ∧ 1 ≤ ‖(poly q).derivative.derivative.eval t‖ ∧
      (poly q).eval t = p.eval t := by
  have hneg := negative_constant h hd hp
  rw [← he,← coeff_zero_eq_eval_zero,poly,coeff_map,coeff_zero_eq_eval_zero] at hneg
  have hn : q.eval 0 < 0 := by
    change (((q.eval 0:ℤ):ℂ).re) < 0 at hneg
    simp only [Complex.intCast_re] at hneg
    exact_mod_cast hneg
  rw [he]
  refine ⟨perturbed_bounds h hp,hn,large_second h hd hp,?_⟩
  rw [eval_sub,eval_mul,quad_eval,mul_zero,sub_zero]

end
end ZilberPink.Precision.LineApprox
