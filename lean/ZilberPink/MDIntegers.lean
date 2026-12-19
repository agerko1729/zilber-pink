import ZilberPink.IntegralSpan
import ZilberPink.MetricCompact
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Bounded conjugates of polynomial values on integral points

Only finitely many integer-valued monomials occur. The vectors of
coefficients whose conjugates give bounded functions form a descended
complex subspace. A spanning family of integral coefficient vectors
therefore has finite image, as does every linear combination.
-/

namespace ZilberPink.FixedSpan

open Set

variable {Y I : Type} [Fintype I]

private def boundedConjugates (T : Y → Matrix I Unit ℂ →ₗ[ℂ] ℂ) :
    Submodule ℂ (Matrix I Unit ℂ) where
  carrier := {v | ∀ σ : ℂ ≃+* ℂ, ∃ B : ℝ, ∀ y, ‖T y (v.map σ)‖ ≤ B}
  zero_mem' σ := by
    refine ⟨0, fun y => ?_⟩
    rw [Matrix.map_zero _ (map_zero σ), map_zero, norm_zero]
  add_mem' := by
    intro a b ha hb σ
    obtain ⟨A, hA⟩ := ha σ
    obtain ⟨B, hB⟩ := hb σ
    refine ⟨A + B, fun y => ?_⟩
    have he : (a + b).map σ = a.map σ + b.map σ := Matrix.ext fun _ _ => map_add σ _ _
    rw [he, map_add]
    exact (norm_add_le _ _).trans (add_le_add (hA y) (hB y))
  smul_mem' := by
    intro c a ha σ
    obtain ⟨A, hA⟩ := ha σ
    refine ⟨‖σ c‖ * A, fun y => ?_⟩
    have he : (c • a).map σ = σ c • a.map σ := Matrix.ext fun _ _ => map_mul σ _ _
    rw [he, map_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left (hA y) (norm_nonneg _)

theorem finite_values_of_bounded_conjugates (T : Y → Matrix I Unit ℂ →ₗ[ℂ] ℂ)
    (hi : ∀ y v, Integral v → ∃ n : ℤ, (n : ℂ) = T y v) (v : Matrix I Unit ℂ)
    (hv : ∀ σ : ℂ ≃+* ℂ, ∃ B : ℝ, ∀ y, ‖T y (v.map σ)‖ ≤ B) :
    (range fun y => T y v).Finite := by
  let U := boundedConjugates T
  have hU : ∀ (σ : ℂ ≃+* ℂ) a, a ∈ U → a.map σ ∈ U :=
    fun σ _ h τ => h (σ.trans τ)
  obtain ⟨k, b, _, he, hb⟩ := integral_basis U hU
  have hf (i : Fin k) : (range fun y => T y (b i)).Finite := by
    have hm : b i ∈ U := he ▸ Submodule.subset_span (mem_range_self i)
    obtain ⟨B, hB⟩ := hm (RingEquiv.refl ℂ)
    obtain ⟨N, hN⟩ := exists_int_gt B
    apply ((finite_Icc (-N) N).image fun n : ℤ => (n : ℂ)).subset
    rintro _ ⟨y, rfl⟩
    obtain ⟨n, hn⟩ := hi y _ (hb i)
    refine ⟨n, ?_, hn⟩
    have ha : |(n : ℝ)| ≤ (N : ℝ) := by
      rw [← Complex.norm_intCast, hn]
      exact (hB y).trans hN.le
    change -N ≤ n ∧ n ≤ N
    exact_mod_cast abs_le.mp ha
  have hm : v ∈ Submodule.span ℂ (range b) := by rw [he]; exact hv
  clear hv
  induction hm using Submodule.span_induction with
  | mem v h => obtain ⟨i, rfl⟩ := h; exact hf i
  | zero => exact (finite_singleton 0).subset (by rintro _ ⟨y, rfl⟩; simp)
  | add a b _ _ ha hb =>
    apply (ha.image2 (· + ·) hb).subset
    rintro _ ⟨y, rfl⟩
    exact ⟨_, mem_range_self y, _, mem_range_self y, (map_add _ _ _).symm⟩
  | smul c a _ ha =>
    apply (ha.image (c • ·)).subset
    rintro _ ⟨y, rfl⟩
    exact ⟨_, mem_range_self y, (map_smul _ _ _).symm⟩

theorem finite_eval_of_bounded_conjugates (p : MvPolynomial I ℂ) (x : Y → I → ℂ)
    (hi : ∀ y i, ∃ n : ℤ, (n : ℂ) = x y i)
    (hv : ∀ σ : ℂ ≃+* ℂ, ∃ B : ℝ, ∀ y, ‖σ (MvPolynomial.eval (x y) p)‖ ≤ B) :
    (range fun y => MvPolynomial.eval (x y) p).Finite := by
  classical
  choose a ha using hi
  let m (y : Y) (d : p.support) : ℤ := ∏ i, a y i ^ d.val i
  let v : Matrix p.support Unit ℂ := fun d _ => p.coeff d
  let T (y : Y) : Matrix p.support Unit ℂ →ₗ[ℂ] ℂ := {
    toFun := fun u => ∑ d, u d () * (m y d : ℂ)
    map_add' := by intro u w; simp [add_mul, Finset.sum_add_distrib]
    map_smul' := by intro c u; simp [mul_assoc, Finset.mul_sum] }
  have ht (y : Y) (u : Matrix p.support Unit ℂ) (hu : Integral u) : ∃ n : ℤ, (n : ℂ) = T y u := by
    choose b hb using hu
    refine ⟨∑ d, b d () * m y d, ?_⟩
    change _ = ∑ d, u d () * (m y d : ℂ)
    simp only [Int.cast_sum, Int.cast_mul, hb]
  have he (y : Y) : MvPolynomial.eval (x y) p = T y v := by
    rw [MvPolynomial.eval_eq', ← Finset.sum_coe_sort]
    change _ = ∑ d : p.support, p.coeff d.val * (m y d : ℂ)
    simp only [m, Int.cast_prod, Int.cast_pow, ha]
  simp only [he] at hv ⊢
  apply finite_values_of_bounded_conjugates T ht v
  intro σ
  have he' (y : Y) : T y (v.map σ) = σ (T y v) := by
    change (∑ d, σ (v d ()) * (m y d : ℂ)) = σ (∑ d, v d () * (m y d : ℂ))
    simp only [map_sum, map_mul, map_intCast]
  simpa only [he'] using hv σ

end ZilberPink.FixedSpan
