import ZilberPink.LineApproxLocalProduct

/-!
# Bounding the product of root heights

Insert the leading coefficient by the product formula.
Then the finite places contribute at most one.
-/

namespace ZilberPink.Precision.LineApprox

open Polynomial
noncomputable section

open NumberField Function

variable {K : Type} [Field K] [NumberField K]

private theorem finite_max (x : K) :
    HasFiniteMulSupport (fun w : FinitePlace K => max (w x) 1) := by
  rcases eq_or_ne x 0 with rfl|hx
  · simp [HasFiniteMulSupport,FinitePlace.coe_apply]
  refine (FinitePlace.hasFiniteMulSupport hx).subset ?_
  intro w hw he
  change w x = 1 at he
  exact hw (by change max (w x) 1 = 1; rw [he,max_self])

variable {f : Polynomial ℤ} {s : Finset K}
    (hf : f.map (Int.castRingHom K) = C (f.leadingCoeff:K) * ∏ x ∈ s, (X-C x))
include hf

private theorem finite_products (hn : (f.leadingCoeff:K) ≠ 0) :
    (∏ᶠ w : FinitePlace K, w (f.leadingCoeff:K)) *
      (∏ x ∈ s, ∏ᶠ w : FinitePlace K, max (w x) 1) ≤ 1 := by
  have ha := FinitePlace.hasFiniteMulSupport hn
  have hb : HasFiniteMulSupport (fun w : FinitePlace K => ∏ x ∈ s, max (w x) 1) := by
    have he := finite_max (K:=K)
    fun_prop
  rw [prod_finprod_comm _ _ (fun x _ => finite_max x),← finprod_mul_distrib ha hb]
  calc
    _ ≤ ∏ᶠ _ : FinitePlace K, (1:ℝ) :=
      finprod_le_finprod (by fun_prop) (fun w => mul_nonneg (w.val.nonneg _) (by positivity))
        (by fun_prop) (finite_product hf)
    _ = _ := finprod_one

private theorem infinite_products :
    (∏ w : InfinitePlace K, w (f.leadingCoeff:K)^w.mult) *
      (∏ x ∈ s, ∏ w : InfinitePlace K, (max (w x) 1)^w.mult) =
        (poly f).mahlerMeasure ^ Module.finrank ℚ K := by
  rw [Finset.prod_comm,← Finset.prod_mul_distrib,← InfinitePlace.sum_mult_eq,← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro w _
  rw [Finset.prod_pow,← mul_pow,infinite_product hf]

theorem height_product (hn : f ≠ 0) :
    ∏ x ∈ s, Height.mulHeight₁ x ≤ (poly f).mahlerMeasure ^ Module.finrank ℚ K := by
  have hl : (f.leadingCoeff:K) ≠ 0 := by exact_mod_cast leadingCoeff_ne_zero.mpr hn
  have hf' := finite_products hf hl
  have hi := infinite_products hf
  have hp := prod_abs_eq_one hl
  simp only [NumberField.mulHeight₁_eq,Finset.prod_mul_distrib]
  conv_lhs =>
    rw [← one_mul (_ * _)]
    lhs
    rw [← hp]
  rw [mul_mul_mul_comm,hi]
  exact mul_le_of_le_one_right (pow_nonneg (mahlerMeasure_pos_of_ne_zero (poly_ne hn)).le _) hf'

end
end ZilberPink.Precision.LineApprox
