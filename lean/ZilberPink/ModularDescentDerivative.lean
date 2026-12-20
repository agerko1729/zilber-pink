import ZilberPink.HiggsScalarDerivation
import Mathlib.RingTheory.Derivation.MapCoeffs
import Mathlib.Algebra.Polynomial.RingDivision

/-!
# Coefficient variations and ramification of a polynomial

At a root defined over the algebraic numbers, coefficient
differentiation preserves the full multiplicity. At any other
root the multiplicity drops by at most one.
-/

namespace ZilberPink.ArithmeticDerivation

open Polynomial
noncomputable section

variable (δ : ArithmeticDerivation)

abbrev polynomial : Derivation (algebraicClosure ℚ ℂ) (Polynomial ℂ) (Polynomial ℂ) :=
  PolynomialModule.equivPolynomialSelf.compDer δ.mapCoeffs

theorem polynomial_coeff (p : Polynomial ℂ) (n : ℕ) : (polynomial δ p).coeff n = δ (p.coeff n) := rfl

theorem polynomial_degree (p : Polynomial ℂ) : (polynomial δ p).natDegree ≤ p.natDegree := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
  rw [polynomial_coeff,coeff_eq_zero_of_natDegree_lt hn,map_zero]

theorem polynomial_X : polynomial δ X = 0 := by
  ext i
  rw [polynomial_coeff,coeff_X,coeff_zero]
  split_ifs <;> simp

theorem polynomial_C (a : ℂ) : polynomial δ (C a) = C (δ a) := by
  ext i
  rw [polynomial_coeff,coeff_C,coeff_C]
  split_ifs <;> simp

theorem polynomial_fixed_root {p : Polynomial ℂ} {x : ℂ} (hx : IsAlgebraic ℚ x) :
    (X-C x) ^ p.rootMultiplicity x ∣ polynomial δ p := by
  obtain ⟨q,hq⟩ := p.pow_rootMultiplicity_dvd x
  have he : polynomial δ ((X-C x) ^ p.rootMultiplicity x) = 0 := by
    rw [Derivation.leibniz_pow,map_sub,polynomial_X,polynomial_C,δ.kills hx,map_zero,sub_self,smul_zero,smul_zero]
  refine ⟨polynomial δ q,?_⟩
  conv_lhs => rw [hq,Derivation.leibniz,he,smul_zero,add_zero,smul_eq_mul]

theorem polynomial_root {p : Polynomial ℂ} (x : ℂ) :
    (X-C x) ^ (p.rootMultiplicity x - 1) ∣ polynomial δ p := by
  obtain ⟨q,hq⟩ := p.pow_rootMultiplicity_dvd x
  conv_rhs => rw [hq,Derivation.leibniz,smul_eq_mul,smul_eq_mul,Derivation.leibniz_pow,nsmul_eq_mul,smul_eq_mul]
  exact dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow _ (Nat.sub_le _ _)) _)
    (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _)

end
end ZilberPink.ArithmeticDerivation
