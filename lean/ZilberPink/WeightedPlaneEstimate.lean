import ZilberPink.WeightedPlaneGap

/-!
# The weighted estimate for the Cauchy–Riemann operator

The two Wirtinger derivatives in the identity include the
factor one half. The final norm bound uses the unscaled
derivative of the plane atlas.
-/

namespace ZilberPink.RiemannCover.WeightedPlane

open Function Set Filter MeasureTheory Energy
noncomputable section
variable {Ω : Type} [TopologicalSpace Ω] {A : PlaneAtlas Ω} [MeasurableSpace Ω] [BorelSpace Ω] [T2Space Ω]

theorem identity (N : ℕ) (f : tests A) :
    (∫ x, h (A.proj x)^N *
      (‖W A plus f.val x / 2‖^2 - ‖W A minus f.val x / 2 + N * star (A.proj x) * f.val x / h (A.proj x)‖^2)
      ∂A.area) =
      (N : ℝ) * (∫ x, h (A.proj x)^N / h (A.proj x)^2 * ‖f.val x‖^2 ∂A.area) := by
  have he := integral_defect N f
  unfold defect gap at he
  have ht := integral_sub ((integrable_plus N f).sub (integrable_minus N f)) ((integrable_mass N f).const_mul N)
  simp only [Pi.sub_apply] at ht
  rw [ht,integral_const_mul] at he
  simpa only [D_apply,mul_sub] using sub_eq_zero.mp he

theorem estimate (N : ℕ) (f : tests A) :
    (N : ℝ) * (∫ x, h (A.proj x)^N / h (A.proj x)^2 * ‖f.val x‖^2 ∂A.area) ≤
      ∫ x, h (A.proj x)^N * ‖W A plus f.val x / 2‖^2 ∂A.area := by
  rw [← identity]
  simp_rw [← D_apply,mul_sub]
  rw [integral_sub (integrable_plus N f) (integrable_minus N f)]
  exact sub_le_self _ (integral_nonneg fun _ => mul_nonneg (pow_nonneg (h_pos _).le _) (sq_nonneg _))

theorem estimate_norm_sharp (n : ℕ) (f : tests A) :
    8 * (n + 1 : ℝ) * ‖lift n f‖^2 ≤ ‖lift (n+1) (diff A plus f)‖^2 := by
  have he := estimate (2*(n+1)) f
  have hh (z : ℂ) : h z ^ (2*(n+1)) / h z ^ 2 = h z ^ (2*n) := by
    rw [show 2*(n+1) = 2*n+2 by omega,pow_add,mul_div_cancel_right₀ _ (pow_ne_zero _ (h_ne z))]
  simp_rw [hh,← D_apply] at he
  rw [← norm_lift_sq,← norm_lift_sq,D,map_smul,norm_smul] at he
  norm_num at he
  linarith

theorem estimate_norm (n : ℕ) (f : tests A) :
    (n : ℝ) * ‖lift n f‖^2 ≤ ‖lift (n+1) (diff A plus f)‖^2 := by
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (estimate_norm_sharp n f)
  linarith [Nat.cast_nonneg (α := ℝ) n]

end
end ZilberPink.RiemannCover.WeightedPlane
