import Mathlib.RingTheory.MvPolynomial.Basic
import ZilberPink.FiniteProjection
import ZilberPink.IntegralRoot

namespace ZilberPink.PrimeChart

open Coordinates

/-- Off a polynomial exceptional set, every complex root of the specialized
minimal polynomial is simple. -/
theorem exists_simple_test {d : ℕ} {B : Type} [CommRing B] [IsDomain B] [Algebra ℂ B]
    [Algebra (Pol d) B] [IsScalarTower ℂ (Pol d) B] [FaithfulSMul (Pol d) B]
    [Algebra.IsIntegral (Pol d) B] (x : B) :
    ∃ p : Pol d, p ≠ 0 ∧ ∀ (t : Vec d) (z : ℂ),
      MvPolynomial.eval t p ≠ 0 → (minpoly (Pol d) x).eval₂ (MvPolynomial.eval t) z = 0 →
      (minpoly (Pol d) x).derivative.eval₂ (MvPolynomial.eval t) z ≠ 0 := by
  have hi := Algebra.IsIntegral.isIntegral (R := Pol d) x
  let f := minpoly (Pol d) x
  have hb : Polynomial.aeval x f.derivative ≠ 0 := by
    intro h
    have hd : f ∣ f.derivative := minpoly.isIntegrallyClosed_dvd hi h
    have hz := Polynomial.eq_zero_of_dvd_of_degree_lt hd
      (Polynomial.degree_derivative_lt (minpoly.monic hi).ne_zero)
    exact (minpoly.natDegree_pos hi).ne' (Polynomial.natDegree_eq_zero_of_derivative_eq_zero hz)
  obtain ⟨p, hp, h⟩ := exists_base_test (d := d) hb
  refine ⟨p, hp, fun t z ht hz => ?_⟩
  obtain ⟨g, hg, rfl⟩ := lift_root x t z hz
  have he : g.toRingHom.comp (algebraMap (Pol d) B) = MvPolynomial.eval t := RingHom.ext hg
  rw [← he]
  change f.derivative.eval₂ (g.toRingHom.comp _) (g.toRingHom x) ≠ 0
  rw [← Polynomial.hom_eval₂]
  exact h t g hg ht

end ZilberPink.PrimeChart
