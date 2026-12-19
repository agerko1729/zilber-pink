import ZilberPink.ACCTranslation
import ZilberPink.ABWVectors

/-!
# Monomial coordinates before restriction

The list of exponents depends only on the matrix
size and the degree bound. Evaluation at the identity
is an integral row independent of the representation.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]

namespace MatrixRows

open MvPolynomial

variable {Γ : Type} [Group Γ] {r d : ℕ}

namespace Poly

open ShortRows

def exponents (r d : ℕ) : Set (Fin r × Fin r →₀ ℕ) := {e | e.sum (fun _ a => a) ≤ d}

instance (r d : ℕ) : Fintype (exponents r d) := by
  let B : Basis (exponents r d) R (Poly R r d) := basisRestrictSupport R _
  letI := B.linearIndependent.finite
  exact Fintype.ofFinite _

def width (r d : ℕ) : ℕ := Fintype.card (exponents r d)

def exponent (j : Fin (width r d)) : exponents r d := (Fintype.equivFin _).symm j

variable (K : Type) [CommRing K]

def basis (r d : ℕ) : Basis (Fin (width r d)) K (Poly K r d) :=
  (basisRestrictSupport K (exponents r d)).reindex (Fintype.equivFin _)

theorem basis_val (j : Fin (width r d)) : (basis K r d j).val = monomial (exponent j).val 1 := by
  let b : Basis (exponents r d) K (Poly K r d) := basisRestrictSupport K _
  have he : basis K r d j = b (exponent j) := b.reindex_apply (Fintype.equivFin _) j
  rw [he,← Basis.repr_symm_single_one]
  exact Finsupp.supportedEquivFinsupp_symm_single («R» := K) (exponents r d) (exponent j) 1

def decode (r d : ℕ) : (Fin (width r d) → K) ≃ₗ[K] Poly K r d := (basis K r d).equivFun.symm

theorem decode_single (j : Fin (width r d)) : decode K r d (Pi.single j 1) = basis K r d j := by
  apply (basis K r d).equivFun.injective
  rw [decode,LinearEquiv.apply_symm_apply]
  ext i
  simp [Pi.single_apply,eq_comm]

theorem decode_standard (j : Fin (width r d)) :
    decode R r d (column (Pi.single j 1)) = basis R r d j := by
  rw [show column (Pi.single j 1) = Pi.single j 1 from funext fun i => by simp [column,Pi.single_apply],decode_single]

def initial (r d : ℕ) : ZVec (width r d) := fun i => applyAt 1 (basis ℤ r d i)

theorem apply_basis_one (i : Fin (width r d)) : applyAt 1 (basis K r d i) = (initial r d i:K) := by
  let t := Int.castRingHom K
  have he : t ∘ coordinates (1 : Matrix (Fin r) (Fin r) ℤ) = coordinates (1 : Matrix (Fin r) (Fin r) K) := by
    ext j
    simp [coordinates,Matrix.one_apply]
  change eval (coordinates 1) (basis K r d i).val = t (eval (coordinates 1) (basis ℤ r d i).val)
  rw [basis_val,basis_val,eval₂_comp,← eval_map,map_monomial,map_one t,he]

theorem eval_initial : (applyAt 1).comp (decode R r d).toLinearMap = test (initial r d) := by
  apply LinearMap.ext_on standard_columns
  rintro _ ⟨j,rfl⟩
  change applyAt 1 (decode R r d (column (Pi.single j 1))) = test (initial r d) (column (Pi.single j 1))
  rw [decode_standard,apply_basis_one,test_column,dotProduct_single_one]

end Poly

end MatrixRows

end
end ZilberPink.DyadicOrbit
