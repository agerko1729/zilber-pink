import ZilberPink.ATTest
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Nullstellensatz

/-!
# Specializing finite field data to the complex numbers

Finitely many matrix entries, polynomial coefficients and
inverses are in a finitely generated rational algebra.
A maximal ideal gives a specialization to a number field.
-/

namespace ZilberPink.Arithmetic

open Set MvPolynomial

variable {K : Type*} [Field K] [CharZero K]

theorem exists_complex_reduction {S : Set K} (hS : S.Finite) :
    ∃ R : Subalgebra ℚ K, S ⊆ R ∧ Nonempty (R →+* ℂ) := by
  let R := Algebra.adjoin ℚ S
  haveI : Algebra.FiniteType ℚ R := Algebra.FiniteType.adjoin_of_finite hS
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  haveI := hm
  letI := Ideal.Quotient.field m
  haveI : Module.Finite ℚ (R ⧸ m) := finite_of_finite_type_of_isJacobsonRing ℚ _
  let φ : (R ⧸ m) →ₐ[ℚ] ℂ := IsAlgClosed.lift
  exact ⟨R, Algebra.subset_adjoin, ⟨φ.toRingHom.comp (Ideal.Quotient.mk m)⟩⟩

theorem exists_matrix_reduction {I J : Type*} [Finite I] [Finite J] {s : ℕ}
    (M : I → Square K s) (p : J → MvPolynomial (Fin (s*s)) K) (v : J → K) :
    ∃ (R : Subalgebra ℚ K) (_ : R →+* ℂ)
      (T : I → Square R s) (q : J → MvPolynomial (Fin (s*s)) R),
      (∀ i, (T i).map R.val.toRingHom = M i) ∧
      (∀ j, (q j).map R.val.toRingHom = p j) ∧ (∀ j, v j ∈ R) := by
  let u := fun a : I × Fin s × Fin s => M a.1 a.2.1 a.2.2
  let b := fun j => ((p j).coeffs : Set K)
  obtain ⟨R,h,⟨f⟩⟩ := exists_complex_reduction
    (((finite_range u).union (finite_iUnion (f := b) (fun j => (p j).coeffs.finite_toSet))).union (finite_range v))
  let T : I → Square R s := fun i j k => ⟨M i j k, h (.inl (.inl ⟨(i,j,k),rfl⟩))⟩
  have he (j) : p j ∈ range (MvPolynomial.map R.val.toRingHom) := by
    apply mem_range_map_iff_coeffs_subset.mpr
    exact fun a ha => ⟨⟨a, h (.inl (.inr (mem_iUnion_of_mem j ha)))⟩, rfl⟩
  choose q hq using he
  exact ⟨R, f, T, q, fun _ => rfl, hq, fun j => h (.inr (mem_range_self j))⟩

end ZilberPink.Arithmetic
