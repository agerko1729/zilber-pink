import ZilberPink.HeightEmbedding

/-!
# Precision needed to force vanishing of algebraic data
-/

namespace ZilberPink.RatioLog

open NumberField
open scoped NumberField
noncomputable section

variable {K : Type} [Field K] {x y : K} {m n : ℕ}

structure Sized (x : K) (m : ℕ) : Prop where
  integral : IsIntegral ℤ x
  bound : ∀ σ : K →+* ℂ, ‖σ x‖ ≤ (2:ℝ)^m

namespace Sized

theorem nat {i : ℕ} (h : i ≤ 2^m) : Sized (i:K) m := by
  refine ⟨(integralClosure ℤ K).natCast_mem i,fun σ => ?_⟩
  rw [map_natCast,Complex.norm_natCast]
  exact_mod_cast h

theorem int {i : ℤ} (h : |i| ≤ 2^m) : Sized (i:K) m := by
  refine ⟨(integralClosure ℤ K).intCast_mem i,fun σ => ?_⟩
  rw [map_intCast,Complex.norm_intCast]
  exact_mod_cast h

theorem mono (hx : Sized x m) (h : m ≤ n) : Sized x n :=
  ⟨hx.integral,fun σ => (hx.bound σ).trans (pow_le_pow_right₀ (by norm_num) h)⟩

theorem add (hx : Sized x m) (hy : Sized y m) : Sized (x+y) (m+1) := by
  refine ⟨hx.integral.add hy.integral,fun σ => ?_⟩
  rw [map_add,pow_succ]
  linarith [norm_add_le (σ x) (σ y),hx.bound σ,hy.bound σ]

theorem mul (hx : Sized x m) (hy : Sized y n) : Sized (x*y) (m+n) := by
  refine ⟨hx.integral.mul hy.integral,fun σ => ?_⟩
  rw [map_mul,norm_mul,pow_add]
  exact mul_le_mul (hx.bound σ) (hy.bound σ) (norm_nonneg _) (by positivity)

theorem pow (hx : Sized x m) (k : ℕ) : Sized (x^k) (m*k) := by
  refine ⟨hx.integral.pow k,fun σ => ?_⟩
  rw [map_pow,norm_pow,pow_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) (hx.bound σ) _

theorem sum {I : Type} [Fintype I] {f : I → K} (h : ∀ i, Sized (f i) m) (hn : Fintype.card I ≤ 2^n) :
    Sized (∑ i, f i) (n+m) := by
  constructor
  · exact (integralClosure ℤ K).sum_mem fun i _ => (h i).integral
  intro σ
  rw [map_sum,pow_add]
  calc
    _ ≤ ∑ i, ‖σ (f i)‖ := norm_sum_le _ _
    _ ≤ ∑ _ : I, (2:ℝ)^m := Finset.sum_le_sum fun i _ => (h i).bound σ
    _ ≤ _ := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)

variable [NumberField K]

theorem height (hx : Sized x m) : Height.mulHeight₁ x ≤ (2:ℝ)^(m*Module.finrank ℚ K) := by
  have hf (w : FinitePlace K) : max (w x) 1 = 1 := by
    rw [← w.norm_embedding_eq]
    exact max_eq_right (FinitePlace.norm_le_one K w.maximalIdeal ⟨x,hx.integral⟩)
  have he (w : InfinitePlace K) : max (w x) 1 ≤ (2:ℝ)^m := by
    rw [← w.norm_embedding_eq]
    exact max_le (hx.bound _) (one_le_pow₀ (by norm_num))
  rw [NumberField.mulHeight₁_eq]
  simp only [hf,finprod_one,mul_one]
  rw [pow_mul,← InfinitePlace.sum_mult_eq,← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod (fun _ _ => by positivity) fun w _ =>
    pow_le_pow_left₀ (by positivity) (he w) _

theorem eq_zero (hx : Sized x m) (σ : K →+* ℂ) (h : (2:ℝ)^(m*Module.finrank ℚ K)*‖σ x‖ < 1) : x = 0 := by
  by_contra hn
  have hu := HeightBox.norm_embedding_le_mulHeight₁ σ x⁻¹
  rw [map_inv₀,norm_inv,Height.mulHeight₁_inv] at hu
  have hv := mul_le_mul_of_nonneg_right (hu.trans hx.height) (norm_nonneg (σ x))
  rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr ((map_ne_zero σ).mpr hn))] at hv
  exact h.not_ge hv

end Sized

end
end ZilberPink.RatioLog
