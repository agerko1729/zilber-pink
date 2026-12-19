import ZilberPink.AffinePowerPrincipal
import ZilberPink.AffineRationalMultiple

/-!
# Rational polynomials for affine powers
-/

namespace ZilberPink.Coordinates.AffinePrincipal

open MvPolynomial PrimeChart
noncomputable section

variable {d : ℕ} (q : RationalPolynomial d)

def rationalPower : (k : ℕ) → RationalPolynomial (d*k)
  | 0 => 1
  | k+1 => rename (Fin.castAdd d) (rationalPower k) * rename (Fin.natAdd (d*k)) q

theorem map_rationalPower (k : ℕ) :
    rationalMap (d*k) (rationalPower q k) = powerPolynomial (rationalMap d q) k := by
  induction k with
  | zero => exact map_one _
  | succ k ih =>
    change rationalMap (d*k+d) (rename (Fin.castAdd d) (rationalPower q k) * rename (Fin.natAdd (d*k)) q) =
      productPolynomial (powerPolynomial (rationalMap d q) k) (rationalMap d q)
    rw [← ih,productPolynomial]
    simp only [rationalMap,map_mul,map_rename]

theorem rationalPower_ne_zero (hq : q ≠ 0) (k : ℕ) : rationalPower q k ≠ 0 := by
  intro he
  have h := powerPolynomial_ne_zero (rationalMap d q) (rationalMap_ne hq) k
  rw [← map_rationalPower,he,map_zero] at h
  exact h rfl

theorem algebraic_rationalPower (k : ℕ) : ArithmeticProjection.Algebraic (powerPolynomial (rationalMap d q) k) := by
  rw [← map_rationalPower]
  exact rationalMap_algebraic _

end
end ZilberPink.Coordinates.AffinePrincipal
