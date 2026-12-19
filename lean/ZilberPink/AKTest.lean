import ZilberPink.ATTest

/-!
# Base-field polynomial differentials

At points and directions over the base field, applying
a linear functional to the polynomial and its differential
gives the value and differential of a base-field polynomial.
-/

namespace ZilberPink.Arithmetic

open MvPolynomial

variable {k K I : Type*} [Field k] [Field K] [Algebra k K] [Fintype I] (f : K →ₗ[k] k)

private theorem cast_mul (a : k) (b : K) : f (algebraMap k K a * b) = a * f b := by
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

private theorem mul_cast (b : K) (a : k) : f (b * algebraMap k K a) = f b * a := by
  rw [mul_comm b, cast_mul, mul_comm]

theorem exists_diffTest_of_linear (p : MvPolynomial I K) : ∃ q : MvPolynomial I k,
    (∀ z, eval z q = f (eval (algebraMap k K ∘ z) p)) ∧
    (∀ z v, diffTest q z v = f (diffTest p (algebraMap k K ∘ z) (algebraMap k K ∘ v))) := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨C (f a), fun _ => by simp, fun _ _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨a, ha, ha'⟩ := hp
    obtain ⟨b, hb, hb'⟩ := hq
    refine ⟨a + b, fun z => ?_, fun z v => ?_⟩
    · rw [map_add, map_add, map_add, ha, hb]
    · rw [diffTest_add, diffTest_add, map_add, ha', hb']
  | mul_X p i hp =>
    obtain ⟨q, hq, hq'⟩ := hp
    refine ⟨q * X i, fun z => ?_, fun z v => ?_⟩
    · simp only [map_mul, eval_X, Function.comp_apply, mul_cast, hq]
    · simp only [diffTest_mul, eval_X, diffTest_X, Function.comp_apply, map_add, mul_cast, hq, hq']

theorem diffTest_apply_linear (p : MvPolynomial I k) (z : I → k) (v : I → K) :
    diffTest p z (f ∘ v) = f (diffTest (p.map (algebraMap k K)) (algebraMap k K ∘ z) v) := by
  simp only [diffTest, pderiv_map, eval_map, ← eval₂_comp, Function.comp_apply, map_sum, cast_mul]

theorem diffTest_map_field (p : MvPolynomial I k) (z v : I → k) :
    diffTest (p.map (algebraMap k K)) (algebraMap k K ∘ z) (algebraMap k K ∘ v) =
      algebraMap k K (diffTest p z v) := by
  simp only [diffTest, pderiv_map, eval_map, ← eval₂_comp, Function.comp_apply, map_sum, map_mul]

end ZilberPink.Arithmetic
