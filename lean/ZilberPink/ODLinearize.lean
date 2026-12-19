import ZilberPink.TensorPolynomial
import Mathlib.Algebra.Polynomial.Coeff

/-!
# Reading homogeneous polynomial tests on pure tensors

For every degree take the corresponding coefficient
after restricting the polynomial to the line through
a vector. That coefficient is linear on the tensor power.
-/

namespace ZilberPink.OrbitDescent

open MvPolynomial

variable {I : Type}

def purePower (m : ℕ) (x : I → ℂ) (v : Fin m → I) : ℂ := ∏ k, x (v k)

noncomputable def onLine (x : I → ℂ) : MvPolynomial I ℂ →+* Polynomial ℂ :=
  eval₂Hom Polynomial.C (fun i => Polynomial.C (x i) * Polynomial.X)

theorem eval_onLine (p : MvPolynomial I ℂ) (x : I → ℂ) (a : ℂ) :
    (onLine x p).eval a = eval (a • x) p := by
  have h : (Polynomial.evalRingHom a).comp (onLine x) = eval (a • x) := by
    ext <;> simp [onLine]
    exact mul_comm _ _
  exact DFunLike.congr_fun h p

private def slice (m : ℕ) (i : I) : ((Fin (m + 1) → I) → ℂ) →ₗ[ℂ] ((Fin m → I) → ℂ) where
  toFun v j := v (Fin.cons i j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem slice_pure (m : ℕ) (i : I) (x : I → ℂ) :
    slice m i (purePower (m + 1) x) = x i • purePower m x := by
  ext j
  simp [slice, purePower, Fin.prod_univ_succ]

theorem exists_linear_test (p : MvPolynomial I ℂ) :
    ∀ m, ∃ L : ((Fin m → I) → ℂ) →ₗ[ℂ] ℂ, ∀ x, L (purePower m x) = (onLine x p).coeff m := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    rintro (_ | m)
    · refine ⟨a • LinearMap.proj (Fin.elim0 : Fin 0 → I), fun x => ?_⟩
      simp [onLine, purePower]
    exact ⟨0, fun x => by simp [onLine]⟩
  | add p q hp hq =>
    intro m
    obtain ⟨P, hP⟩ := hp m
    obtain ⟨Q, hQ⟩ := hq m
    exact ⟨P + Q, fun x => by rw [LinearMap.add_apply, hP, hQ, map_add, Polynomial.coeff_add]⟩
  | mul_X p i hp =>
    have he (x : I → ℂ) : onLine x (p * X i) = (Polynomial.C (x i) * onLine x p) * Polynomial.X := by
      rw [map_mul, show onLine x (X i) = _ from eval₂_X .., ← mul_assoc, mul_comm (onLine x p)]
    rintro (_ | m)
    · exact ⟨0, fun x => by rw [he, Polynomial.coeff_mul_X_zero]; rfl⟩
    obtain ⟨P, hP⟩ := hp m
    refine ⟨P.comp (slice m i), fun x => ?_⟩
    rw [LinearMap.comp_apply, slice_pure, map_smul, smul_eq_mul, hP, he,
      Polynomial.coeff_mul_X, Polynomial.coeff_C_mul]

end ZilberPink.OrbitDescent
