import ZilberPink.AffinePowerProduct
import ZilberPink.ABZPowers

/-!
# Ordinary powers as single complements of affine hypersurfaces
-/

namespace ZilberPink.Coordinates.AffinePrincipal

open Function PrimeChart ModelObj
noncomputable section

def originIso : RegularIso origin (obj (1 : Pol 0) one_ne_zero) := by
  let A := obj (1 : Pol 0) one_ne_zero
  have h (x y : A.X) : x = y := vec_injective (1 : Pol 0) (Subsingleton.elim _ _)
  let a := Classical.arbitrary A.X
  let b := Classical.arbitrary origin.X
  let e : origin.X ≃ A.X :=
    ⟨fun _ => a,fun _ => b,fun _ => Subsingleton.elim _ _,fun _ => h _ _⟩
  exact ⟨e,origin.M.regular_const A.M a,A.M.regular_const origin.M b⟩

variable {d : ℕ} (p : Pol d) (hp : p ≠ 0)

/-- Multiply one copy of the polynomial in each of the disjoint tuples of variables. -/
def powerPolynomial : (k : ℕ) → Pol (d*k)
  | 0 => 1
  | k+1 => productPolynomial (powerPolynomial k) p

include hp in
theorem powerPolynomial_ne_zero (k : ℕ) : powerPolynomial p k ≠ 0 := by
  induction k with
  | zero => exact one_ne_zero
  | succ k ih => exact productPolynomial_ne_zero _ _ ih hp

def powerIso : (k : ℕ) → RegularIso (origin.power (obj p hp) k)
    (obj (powerPolynomial p k) (powerPolynomial_ne_zero p hp k))
  | 0 => originIso
  | k+1 => ((powerIso k).product (RegularIso.refl (obj p hp))).trans
      (productIso (powerPolynomial p k) p (powerPolynomial_ne_zero p hp k) hp)

end
end ZilberPink.Coordinates.AffinePrincipal
