import ZilberPink.BoundarySliceIdentity
import Mathlib.Algebra.Polynomial.Reverse

/-! Coordinate factors of a polynomial equation and their values at infinity. -/

namespace ZilberPink.Legendre.RealCM.Boundary

open MvPolynomial Coordinates
noncomputable section
variable {k : ℕ}

def productLevel (f : Fin k → Polynomial ℂ) (c : ℂ) : Set (Vec k) :=
  {v | (∏ i, (f i).eval (v i)) = c}

theorem reverse_value (f : Polynomial ℂ) {x : ℂ} (hx : x ≠ 0) :
    f.reverse.eval x⁻¹ = f.eval x * (x⁻¹) ^ f.natDegree := by
  letI := invertibleOfNonzero hx
  rw [inv_pow,← div_eq_mul_inv,eq_div_iff (pow_ne_zero _ hx)]
  change f.reverse.eval₂ (RingHom.id ℂ) x⁻¹ * _ = f.eval₂ (RingHom.id ℂ) x
  rw [← invOf_eq_inv,Polynomial.eval₂_reverse_mul_pow]

theorem reverse_origin {f : Polynomial ℂ} (hf : f ≠ 0) : f.reverse.eval 0 ≠ 0 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_zero_reverse]
  exact Polynomial.leadingCoeff_ne_zero.mpr hf

theorem product_on_hull {A : Set (Vec k)} (f : Fin k → Polynomial ℂ) (q : Poly k)
    (h : ∀ x ∈ A, (∏ i, (f i).eval (x i)) = eval x q) :
    ∀ x ∈ hull A, (∏ i, (f i).eval (x i)) = eval x q := by
  let p : Poly k := (∏ i, (f i).eval₂ C (X i)) - q
  have he (x : Vec k) (i) : eval x ((f i).eval₂ C (X i)) = (f i).eval (x i) := by
    have hc : (eval x).comp C = RingHom.id ℂ := RingHom.ext fun c => eval_C c
    rw [Polynomial.hom_eval₂,hc,eval_X]
    rfl
  have hp (x : Vec k) : eval x p = 0 ↔ (∏ i, (f i).eval (x i)) = eval x q := by
    simp only [p,map_sub,map_prod,he,sub_eq_zero]
  exact fun x hx => (hp x).mp (hx p fun y hy => (hp y).mpr (h y hy))

end
end ZilberPink.Legendre.RealCM.Boundary
