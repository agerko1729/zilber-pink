import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.Ideal.Operations

/-!
# A uniform exponent for elements of the radical

The exponent may depend polynomially on the degrees and
number of generators. It is independent of the degree
of the element in the radical.
-/

namespace ZilberPink.Separation

def RadicalBound (n : ℕ) : Prop :=
  ∃ C a : ℕ, ∀ (D : ℕ) (F : Finset (MvPolynomial (Fin n) ℂ)), (∀ p ∈ F, p.totalDegree ≤ D) →
    ∀ q ∈ (Ideal.span (F : Set (MvPolynomial (Fin n) ℂ))).radical,
      q ^ (C * (D + F.card + 1)^a) ∈ Ideal.span (F : Set (MvPolynomial (Fin n) ℂ))

end ZilberPink.Separation
