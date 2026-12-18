import Mathlib.NumberTheory.Height.NumberField

/-!
# Bounds at complex embeddings from the number field height

The place defined by any embedding occurs with positive multiplicity
in the archimedean product. Every other height factor is at least one.
-/

namespace ZilberPink.HeightBox

open NumberField

variable {K : Type*} [Field K] [NumberField K]

theorem norm_embedding_le_mulHeight₁ (σ : K →+* ℂ) (x : K) :
    ‖σ x‖ ≤ Height.mulHeight₁ x := by
  classical
  let v := InfinitePlace.mk σ
  let f : InfinitePlace K → ℝ := fun u => max (u x) 1 ^ u.mult
  have hf (u : InfinitePlace K) : 1 ≤ f u := one_le_pow₀ (le_max_right _ _)
  have hfin : 1 ≤ ∏ᶠ u : FinitePlace K, max (u x) 1 :=
    one_le_finprod fun _ => le_max_right _ _
  have hvs : f v ≤ ∏ u, f u := by
    simpa only [Finset.prod_singleton] using
      Finset.prod_mono_set_of_one_le hf (Finset.subset_univ {v})
  have harch : ‖σ x‖ ≤ ∏ u, f u := calc
    ‖σ x‖ = v x := rfl
    _ ≤ max (v x) 1 := le_max_left _ _
    _ ≤ f v := le_self_pow₀ (le_max_right _ _) InfinitePlace.mult_ne_zero
    _ ≤ ∏ u, f u := hvs
  rw [NumberField.mulHeight₁_eq]
  exact harch.trans (le_mul_of_one_le_right ((norm_nonneg _).trans harch) hfin)

theorem norm_embedding_scaled_le (σ : K →+* ℂ) {x : K} {N h : ℕ}
    (hN : (N : ℝ) ≤ Height.mulHeight₁ x) (hx : Height.mulHeight₁ x ≤ (2 : ℝ) ^ h) :
    ‖σ ((N : K) * x)‖ ≤ (2 : ℝ) ^ (2 * h) := by
  rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast, two_mul, pow_add]
  exact mul_le_mul (hN.trans hx) ((norm_embedding_le_mulHeight₁ σ x).trans hx)
    (norm_nonneg _) (by positivity)

end ZilberPink.HeightBox
