import ZilberPink.LegendreDeltaInvariant
import ZilberPink.HeightEmbedding
import ZilberPink.LineApproxAbsolute

/-!
# Archimedean size of a Legendre invariant in terms of arithmetic cost

The logarithmic height in Mathlib is relative to the number field.
The expression below is the field degree times one plus the absolute
logarithmic height. The bound is simultaneous over all embeddings.
-/

namespace ZilberPink.Legendre

noncomputable section

open Height

variable {K : Type} [Field K] [NumberField K]

def parameterCost (x : K) : ℝ := Module.finrank ℚ K + Height.logHeight₁ x

theorem parameterCost_eq (x : K) :
    parameterCost x = Module.finrank ℚ K * (1 + Precision.LineApprox.absoluteHeight x) := by
  have hd : (Module.finrank ℚ K : ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R:=ℚ) (M:=K)).ne'
  rw [parameterCost,Precision.LineApprox.absoluteHeight,mul_add,mul_one,mul_div_cancel₀ _ hd]

theorem one_le_parameterCost (x : K) : 1 ≤ parameterCost x := by
  exact (Nat.one_le_cast.mpr (Module.finrank_pos (R:=ℚ) (M:=K))).trans
    (le_add_of_nonneg_right (Height.zero_le_logHeight₁ x))

private theorem logHeight_invariant (x : K) :
    Height.logHeight₁ (256*(1-x+x^2)^3 / (x^2*(1-x)^2)) ≤ 16 * parameterCost x := by
  have h₂ := logHeight₁_add_le (1:K) 1
  have h₁ := logHeight₁_sub_le (1:K) x
  have h₃ := logHeight₁_add_le (1-x) (x^2)
  have hn := logHeight₁_mul_le ((2:K)^8) ((1-x+x^2)^3)
  have hd := logHeight₁_mul_le (x^2) ((1-x)^2)
  have hh := logHeight₁_mul_le ((2:K)^8*(1-x+x^2)^3) ((x^2*(1-x)^2)⁻¹)
  have hl : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have ht := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ K)) hl
  simp only [NumberField.totalWeight_eq_finrank,logHeight₁_pow,logHeight₁_inv,one_add_one_eq_two,
    logHeight₁_one,Nat.cast_ofNat] at h₂ h₁ h₃ hn hd hh
  rw [parameterCost,div_eq_mul_inv,show (256 : K) = 2^8 by norm_num]
  linear_combination hh + hn + hd + 3*h₃ + 5*h₁ + 8*h₂ + 16*ht + 3*(zero_le_logHeight₁ x)

theorem log_norm_jInvariant (σ : K →+* ℂ) (x : K) :
    Real.log (max 1 ‖jInvariant (σ x)‖) ≤ 16 * parameterCost x := by
  let z := 256*(1-x+x^2)^3 / (x^2*(1-x)^2)
  have he : σ z = jInvariant (σ x) := by simp only [z,jInvariant,map_div₀,map_mul,map_ofNat,map_pow,map_add,map_sub,map_one]
  rw [← he]
  have h := max_le (Height.one_le_mulHeight₁ z) (HeightBox.norm_embedding_le_mulHeight₁ σ z)
  exact (Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left ..)) h).trans (logHeight_invariant x)

end
end ZilberPink.Legendre
