import ZilberPink.ABTBasis
import ZilberPink.ABQIndependent

/-!
# Rank and basis of the group polynomial lattice

The integer lattice is the image of the integer span of
monomials of bounded total degree. For a rational group
its rank equals the complex dimension of the quotient.
-/

namespace ZilberPink.Coordinates.Jets

open Module Set Submodule
noncomputable section

variable {r : ℕ} (G : Set (Mat r)) (d : ℕ) (hG : RationalGroup G)

include hG

theorem finrank_integralPolynomials :
    finrank ℤ (integralPolynomials G d) = finrank ℂ (groupPolynomials G d) :=
  (basis_of_integral_span (monomialOn G d) (integralPolynomials G d) rfl (span_monomialOn G d)
    (fun _ b => independent_integral G d b hG)).1

theorem exists_integral_basis :
    ∃ b : Basis (Fin (finrank ℂ (groupPolynomials G d))) ℂ (groupPolynomials G d),
      span ℤ (range b) = integralPolynomials G d ∧ ∀ i j, ∃ t : ℤ, (t:ℂ) = b.repr (monomialOn G d i) j :=
  (basis_of_integral_span (monomialOn G d) (integralPolynomials G d) rfl (span_monomialOn G d)
    (fun _ b => independent_integral G d b hG)).2

end
end ZilberPink.Coordinates.Jets
