import ZilberPink.ACCPresentation
import ZilberPink.ACCCoefficients

/-!
# Universal polynomials for the monomial representation

Each column of the action on coefficients is obtained
by translating a single monomial. Its coordinates
are fixed integral polynomials in the original entries.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]

namespace MatrixRows

open MvPolynomial

variable {Γ : Type} [Group Γ] {r d : ℕ}

namespace Poly

variable {K T : Type} [CommRing K] [CommRing T] [IsDomain K] [IsDomain T]
    (B : Matrix (Fin r) (Fin r) K) (i j : Fin (width r d))

def entry : K := (translate B (basis K r d j)).val.coeff (exponent i).val

private theorem translated_monomial :
    (translate B (basis K r d j)).val =
      ∏ a ∈ (exponent j).val.support, (∑ k, X (a.1,k) * C (B k a.2)) ^ (exponent j).val a := by
  change bind₁ (fun a : Fin r × Fin r => ∑ k, X (a.1,k) * C (B k a.2)) (basis K r d j).val = _
  rw [basis_val,bind₁_monomial,map_one,one_mul]

theorem map_entry (f : K →+* T) : f (entry B i j) = entry (B.map f) i j := by
  unfold entry
  rw [← coeff_map,translated_monomial,translated_monomial]
  simp only [map_prod,map_pow,map_sum,map_mul,map_X,map_C,Matrix.map_apply]

def universal (i j : Fin (width r d)) : MvPolynomial (Fin r × Fin r) ℤ :=
  entry (fun a b => X (a,b)) i j

theorem eval_universal : eval₂ (Int.castRingHom K) (coordinates B) (universal i j) = entry B i j := by
  let f := eval₂Hom (Int.castRingHom K) (coordinates B)
  let T : Matrix (Fin r) (Fin r) (MvPolynomial (Fin r × Fin r) ℤ) := fun a b => X (a,b)
  change f (entry T i j) = _
  rw [map_entry,show T.map f = B by ext a b; exact eval₂_X _ _ _]

end Poly

open ShortRows

variable (τ : Γ →* Matrix (Fin r) (Fin r) R) (g : Γ) (i j : Fin (Poly.width r d))

theorem coefficient_entry :
    (coefficientAction τ d).ρ g (column (Pi.single j 1)) i = Poly.entry (τ g) i j := by
  change (Poly.decode R r d).symm (Poly.translate (τ g) (Poly.decode R r d (column (Pi.single j 1)))) i = _
  rw [Poly.decode_standard,Poly.coordinate_eq]
  rfl

theorem coefficient_apply (x : Space (Poly.width r d)) :
    (coefficientAction τ d).ρ g x i = ∑ j, (Poly.entry (τ g) i j) * x j := by
  have h (j : Fin (Poly.width r d)) : (Pi.basisFun R (Fin (Poly.width r d))) j = column (Pi.single j 1) := by
    ext k
    simp [column,Pi.single_apply]
  conv_lhs => rw [← (Pi.basisFun R (Fin (Poly.width r d))).sum_repr x]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,h,coefficient_entry]
  simp [mul_comm]

end MatrixRows

end
end ZilberPink.DyadicOrbit
