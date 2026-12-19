import ZilberPink.LineApproxProduct

/-!
# Products of heights for monic polynomials over number fields

At an infinite place the factor is the Mahler
measure for the restricted embedding. Algebraic
integrality removes the finite places.
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket

open Polynomial
noncomputable section
open scoped NumberField

open NumberField

variable {E F : Type} [Field E] [Field F] [NumberField F]

abbrev coeffMap (σ : E →+* F) := σ.comp (algebraMap (𝓞 E) E)

omit [NumberField F] in
theorem root_integral {f : Polynomial (𝓞 E)} (hf : f.Monic) (σ : E →+* F) {x : F}
    (hx : (f.map (coeffMap σ)).eval x = 0) : IsIntegral ℤ x := by
  letI := (coeffMap σ).toAlgebra
  have h : IsIntegral (𝓞 E) x := ⟨f,hf,by rwa [eval_map] at hx⟩
  exact isIntegral_trans x h

private theorem mulHeight_of_integral {x : F} (hx : IsIntegral ℤ x) :
    Height.mulHeight₁ x = ∏ w : InfinitePlace F, (max (w x) 1)^w.mult := by
  have he (w : FinitePlace F) : max (w x) 1 = 1 := by
    rw [← w.norm_embedding_eq]
    exact max_eq_right (FinitePlace.norm_le_one F w.maximalIdeal ⟨x,hx⟩)
  simp [NumberField.mulHeight₁_eq,he]

omit [NumberField F] in
private theorem infinite_prod (w : InfinitePlace F) (s : Finset F) :
    (∏ x ∈ s, (X-C (w.embedding x))).mahlerMeasure = ∏ x ∈ s, max (w x) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx,Finset.prod_insert hx,mahlerMeasure_mul,ih]
    congr 1
    rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots,roots_X_sub_C,leadingCoeff_X_sub_C]
    simp [w.norm_embedding_eq,max_comm]

def Measures (f : Polynomial (𝓞 E)) (A : ℝ) : Prop :=
  ∀ σ : E →+* ℂ, (f.map (coeffMap σ)).mahlerMeasure ≤ A

theorem height_product {f : Polynomial (𝓞 E)} (hf : f.Monic) (σ : E →+* F) {s : Finset F}
    (he : f.map (coeffMap σ) = ∏ x ∈ s, (X-C x)) {A : ℝ} (h : Measures f A) :
    ∏ x ∈ s, Height.mulHeight₁ x ≤ A ^ Module.finrank ℚ F := by
  classical
  have h₀ (x : F) (hx : x ∈ s) : IsIntegral ℤ x := by
    apply root_integral hf σ
    rw [he,eval_prod]
    exact Finset.prod_eq_zero hx (by simp)
  rw [Finset.prod_congr rfl (fun x hx => mulHeight_of_integral (h₀ x hx)),
    Finset.prod_comm,← InfinitePlace.sum_mult_eq,← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod
  · intros; positivity
  intro w _
  rw [Finset.prod_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [← infinite_prod]
  have hh := h (w.embedding.comp σ)
  rw [show coeffMap (w.embedding.comp σ) = w.embedding.comp (coeffMap σ) from rfl,
    ← Polynomial.map_map,he] at hh
  simpa only [Polynomial.map_prod,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C] using hh

end
end ZilberPink.Precision.LineApprox.LocalPacket
