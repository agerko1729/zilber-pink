import ZilberPink.LineApproxDenominator
import ZilberPink.LineApproxEmbeddings

/-!
# Normalized affine height is independent of the number field

A generator for a power of the denominator ideal
converts the product over finite places into one
over infinite places. Each complex embedding then
occurs with the same multiplicity under extension.
-/

namespace ZilberPink.Precision.LineApprox

open Polynomial
noncomputable section

open NumberField

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]

private theorem height_formula {z c : K} {m : ℕ} (hc : c ≠ 0)
    (he : ∀ w : FinitePlace K, w c = max (w (z^m)) 1) :
    Height.mulHeight₁ z ^ m = ∏ σ : K →+* ℂ, max ‖σ (z^m)‖ 1 / ‖σ c‖ := by
  have h := NumberField.prod_abs_eq_one hc
  rw [prod_infinite] at h
  change (∏ σ : K →+* ℂ, ‖σ c‖) * _ = 1 at h
  have h' := eq_inv_of_mul_eq_one_right h
  rw [← Height.mulHeight₁_pow,NumberField.mulHeight₁_eq,prod_infinite]
  simp_rw [← he]
  rw [h',Finset.prod_div_distrib,div_eq_mul_inv]
  rfl

theorem logHeight_extension [Algebra K F] (z : K) :
    Height.logHeight₁ (algebraMap K F z) = Module.finrank K F * Height.logHeight₁ z := by
  obtain ⟨m,c,hm,hc,h⟩ := exists_denominator z
  have hK := height_formula hc (h K (RingHom.id K))
  simp only [RingHom.id_apply] at hK
  have hF := height_formula ((_root_.map_ne_zero (algebraMap K F)).mpr hc) (h F (algebraMap K F))
  let f := fun σ : K →+* ℂ => max ‖σ (z^m)‖ 1 / ‖σ c‖
  have he : Height.mulHeight₁ (algebraMap K F z) ^ m = (Height.mulHeight₁ z ^ m) ^ Module.finrank K F := by
    rw [hK,hF,← prod_restrict (F := F) f]
    simp only [f,RingHom.comp_apply,map_pow]
  have hl := congrArg Real.log he
  simp only [Real.log_pow,← Height.logHeight₁_eq_log_mulHeight₁] at hl
  apply mul_left_cancel₀ (show (m:ℝ) ≠ 0 by exact_mod_cast hm.ne')
  linarith only [hl]

def absoluteHeight (z : K) : ℝ := Height.logHeight₁ z / Module.finrank ℚ K

theorem absoluteHeight_map (σ : K →+* F) (z : K) : absoluteHeight (σ z) = absoluteHeight z := by
  letI : Algebra K F := σ.toAlgebra
  change absoluteHeight (algebraMap K F z) = _
  unfold absoluteHeight
  rw [logHeight_extension,← Module.finrank_mul_finrank ℚ K F,Nat.cast_mul,mul_comm (Module.finrank ℚ K:ℝ)]
  exact mul_div_mul_left _ _ (by exact_mod_cast (Module.finrank_pos (R:=K) (M:=F)).ne')

end
end ZilberPink.Precision.LineApprox
