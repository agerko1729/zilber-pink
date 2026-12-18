import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Data.Complex.Basic
import Mathlib.Order.KrullDimension
import Mathlib.RingTheory.Spectrum.Prime.RingHom

/-!
# Contraction of an affine prime to the remaining coordinates
-/

namespace ZilberPink.PrimeChart

/-- Affine prime spectrum in the given complex coordinates. -/
abbrev Spec (n : ℕ) := PrimeSpectrum (MvPolynomial (Fin n) ℂ)

/-- Forget the leading coordinate by contracting the prime along
the inclusion of the coefficient ring. -/
noncomputable def tail {n : ℕ} (P : Spec (n + 1)) : Spec n :=
  PrimeSpectrum.comap ((MvPolynomial.finSuccEquiv ℂ n).symm.toRingHom.comp Polynomial.C) P

end ZilberPink.PrimeChart
