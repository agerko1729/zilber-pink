import ZilberPink.BoxHilbertRoots
import ZilberPink.LocalPacketProduct

/-!
# Logarithmic height of a bounded integral Hilbert parameter
-/

namespace ZilberPink.BoxHilbert

open Polynomial
noncomputable section

open NumberField Separation Precision Precision.LineApprox
open scoped NumberField

theorem Small.height {K : CoeffField} [NumberField K] {x : K} (hx : Small x) : HeightLE x 1 := by
  have hi : IsIntegral ℤ x := (isIntegral_algebraMap_iff (algebraMap K ℂ).injective).mp hx.integral
  have he (w : FinitePlace K) : max (w x) 1 = 1 := by
    rw [← w.norm_embedding_eq]
    exact max_eq_right (FinitePlace.norm_le_one K w.maximalIdeal ⟨x,hi⟩)
  have hb (w : InfinitePlace K) : w x ≤ 2 := by
    obtain ⟨σ,hσ⟩ := aut_embeddings (algebraMap K ℂ) w.embedding
    rw [← w.norm_embedding_eq,← hσ]
    exact hx.bound σ
  have hv : Height.mulHeight₁ x ≤ (2:ℝ)^Module.finrank ℚ K := by
    rw [NumberField.mulHeight₁_eq,← InfinitePlace.sum_mult_eq,← Finset.prod_pow_eq_pow_sum]
    simp only [he,finprod_one,mul_one]
    exact Finset.prod_le_prod (fun _ _ => by positivity)
      (fun w _ => pow_le_pow_left₀ (by positivity) (max_le (hb w) (by norm_num)) _)
  unfold HeightLE
  rw [Height.logHeight₁_eq_log_mulHeight₁,Nat.cast_one,one_mul,← Real.log_pow]
  exact Real.log_le_log (Height.mulHeight₁_pos x) hv

end
end ZilberPink.BoxHilbert
