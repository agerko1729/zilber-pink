import ZilberPink.AffinePrincipalArithmetic
import Mathlib.RingTheory.Algebraic.Basic

/-!
# A rational polynomial whose zero set contains a given algebraic hypersurface
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace AffinePrincipal

open PrimeChart MvPolynomial
variable {d : ℕ} (p : Pol d)

abbrev RationalPolynomial (d : ℕ) := MvPolynomial (Fin d) ℚ
abbrev rationalMap (d : ℕ) : RationalPolynomial d →+* Pol d :=
  MvPolynomial.map (algebraMap ℚ ℂ)

theorem rationalMap_algebraic (q : RationalPolynomial d) : ArithmeticProjection.Algebraic (rationalMap d q) := by
  intro e
  rw [rationalMap,MvPolynomial.coeff_map]
  exact isAlgebraic_algebraMap _

theorem rationalMap_ne {q : RationalPolynomial d} (hq : q ≠ 0) : rationalMap d q ≠ 0 :=
  fun h => hq (MvPolynomial.map_injective _ (algebraMap ℚ ℂ).injective (h.trans (map_zero _).symm))

/-- No bound on the degree or height of the multiple is used. -/
theorem rational_multiple (hp : p ≠ 0) (ha : ArithmeticProjection.Algebraic p) :
    ∃ q : RationalPolynomial d, q ≠ 0 ∧ p ∣ rationalMap d q := by
  letI := (rationalMap d).toAlgebra
  have hc : (rationalMap d).comp MvPolynomial.C = MvPolynomial.C.comp (algebraMap ℚ ℂ) :=
    RingHom.ext fun _ => MvPolynomial.map_C _ _
  have hi : IsIntegral (RationalPolynomial d) p := by
    rw [p.as_sum]
    refine IsIntegral.sum _ fun i _ => ?_
    have ht := IsIntegral.map_of_comp_eq (MvPolynomial.C : ℚ →+* RationalPolynomial d)
      (MvPolynomial.C : ℂ →+* Pol d) hc (ha i).isIntegral
    have hu : IsIntegral (RationalPolynomial d) (rationalMap d (monomial i 1)) := isIntegral_algebraMap
    simpa only [rationalMap,MvPolynomial.map_monomial,map_one,C_mul_monomial,mul_one] using ht.mul hu
  exact hi.isAlgebraic.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero hp)

end AffinePrincipal
end
end ZilberPink.Coordinates
