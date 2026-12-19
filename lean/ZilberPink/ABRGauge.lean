import ZilberPink.ABREuclidean
import ZilberPink.ABRUniform
import ZilberPink.ABRRestriction

/-!
# The quotient Hodge gauge on group polynomials

Each polynomial has a minimal lift and the minimal lengths
are represented by Euclidean coordinates. Their choice
does not affect the length.
-/

namespace ZilberPink.Coordinates.Jets

open Module Tensor
open scoped ComplexOrder
noncomputable section

variable {r : ℕ} (G : Set (Mat r)) (d : ℕ)

abbrev PolynomialGauge :=
  groupPolynomials G d ≃ₗ[ℂ] EuclideanSpace ℂ (Fin (finrank ℂ (groupPolynomials G d)))

variable {G d}

def QuotientGauge (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ) (B : Mat r)
    (e : PolynomialGauge G d) : Prop :=
  (∀ v, ‖e (polynomialMap G d v)‖ ≤ weilLength w a Q B v) ∧
  ∀ p, ∃ v, polynomialMap G d v = p ∧ ‖e p‖ = weilLength w a Q B v

variable {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {B : Mat r}

theorem exists_quotientGauge (hB : Polarized w a Q B) (G : Set (Mat r)) (d : ℕ) :
    ∃ e : PolynomialGauge G d, QuotientGauge w a Q B e := by
  have hA := rho_posDef d 1 (weil_posDef hB)
  obtain ⟨t,ht,h⟩ := exists_gram_split hA (polynomialMap G d) (polynomialMap_surjective G d)
  obtain ⟨e,he⟩ := exists_gram_coordinates hA t (Function.LeftInverse.injective ht)
  exact ⟨e,fun v => (he _).le.trans (h v),fun p => ⟨t p,ht p,he p⟩⟩

theorem QuotientGauge.norm_eq {e e' : PolynomialGauge G d} (h : QuotientGauge w a Q B e)
    (h' : QuotientGauge w a Q B e') (p : groupPolynomials G d) : ‖e p‖ = ‖e' p‖ := by
  have hb {f g : PolynomialGauge G d} (hf : QuotientGauge w a Q B f) (hg : QuotientGauge w a Q B g) :
      ‖f p‖ ≤ ‖g p‖ := by
    obtain ⟨v,hv,he⟩ := hg.2 p
    rw [he,← hv]
    exact hf.1 v
  exact le_antisymm (hb h h') (hb h' h)

end
end ZilberPink.Coordinates.Jets
