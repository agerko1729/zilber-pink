import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Complex.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.NumberTheory.NumberField.Basic

/-!
# A common number field for the coefficients of a polynomial

Adjoining the finitely many nonzero coefficients gives a finite
extension of the rationals inside the complex numbers.
-/

namespace ZilberPink.Chow

variable {I : Type}

theorem exists_numberField_polynomial {f : MvPolynomial I ℂ}
    (ha : ∀ e, IsAlgebraic ℚ (f.coeff e)) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* ℂ) (q : MvPolynomial I K),
      q.map σ = f := by
  classical
  let S : Finset ℂ := f.support.image (fun e => f.coeff e)
  let K := IntermediateField.adjoin ℚ (S : Set ℂ)
  have hS : ∀ x ∈ (S : Set ℂ), IsIntegral ℚ x := by
    intro x hx
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hx
    exact (ha e).isIntegral
  have : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin hS
  have : NumberField K := NumberField.of_module_finite ℚ K
  have hc (e : I →₀ ℕ) : f.coeff e ∈ K := by
    by_cases he : e ∈ f.support
    · apply IntermediateField.subset_adjoin
      exact Finset.mem_image.mpr ⟨e, he, rfl⟩
    · rw [MvPolynomial.notMem_support_iff.mp he]
      exact K.zero_mem
  let c (e : I →₀ ℕ) : K := ⟨f.coeff e, hc e⟩
  refine ⟨K, inferInstance, inferInstance, algebraMap K ℂ,
    ∑ e ∈ f.support, MvPolynomial.monomial e (c e), ?_⟩
  simp only [map_sum, MvPolynomial.map_monomial]
  exact f.as_sum.symm

theorem algebraic_numberField_map {K : Type*} [Field K] [NumberField K]
    (σ : K →+* ℂ) (q : MvPolynomial I K) (e : I →₀ ℕ) :
    IsAlgebraic ℚ ((q.map σ).coeff e) := by
  rw [MvPolynomial.coeff_map]
  exact IsAlgebraic.algHom σ.toRatAlgHom (Algebra.IsAlgebraic.isAlgebraic (q.coeff e))

end ZilberPink.Chow
