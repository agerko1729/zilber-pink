import ZilberPink.ABRFlag
import ZilberPink.ABQIntegral

/-!
# The real structure on the polynomial quotient

Conjugate the argument and the value. This operation
fixes the integral polynomial lattice pointwise.
-/

namespace ZilberPink.Coordinates.Jets

open Tensor
noncomputable section

variable {r : ℕ} {G : Set (Mat r)} (hG : RationalGroup G) (d : ℕ)

private def barPoint (T : G) : G :=
  ⟨T.val.map (starRingEnd ℂ),hG.map_mem (starRingAut (R := ℂ)) T.property⟩

private theorem barPoint_barPoint (T : G) : barPoint hG (barPoint hG T) = T :=
  Subtype.ext (Matrix.ext fun _ _ => star_star _)

private def barFunction : (G → ℂ) →ₛₗ[starRingEnd ℂ] (G → ℂ) where
  toFun p T := star (p (barPoint hG T))
  map_add' _ _ := funext fun _ => star_add _ _
  map_smul' _ _ := funext fun _ => map_mul (starRingEnd ℂ) _ _

private theorem barFunction_matrix (v : Tensor.Inputs r d) :
    barFunction hG (matrixFunction G d v) = matrixFunction G d (star v) := by
  funext T
  change (starRingEnd ℂ) (matrixFunction G d v (barPoint hG T)) = _
  rw [matrixFunction_apply,matrixFunction_apply]
  simp only [barPoint,rho_conj,diagonalSum,LinearMap.sum_apply,LinearMap.proj_apply,Matrix.mulVec,
    dotProduct,map_sum,map_mul,Matrix.map_apply,starRingEnd_apply,star_star,Pi.star_apply]

private theorem barFunction_mem (p : groupPolynomials G d) :
    barFunction hG p.val ∈ groupPolynomials G d := by
  obtain ⟨v,rfl⟩ := polynomialMap_surjective G d p
  change barFunction hG (matrixFunction G d v) ∈ _
  rw [barFunction_matrix]
  exact matrixFunction_mem _ _ _

def polynomialConjugation : groupPolynomials G d →ₛₗ[starRingEnd ℂ] groupPolynomials G d :=
  ((barFunction hG).comp (groupPolynomials G d).subtype).codRestrict _ (barFunction_mem hG d)

theorem polynomialConjugation_apply (p : groupPolynomials G d) (T : G) :
    (polynomialConjugation hG d p).val T =
      star (p.val ⟨T.val.map (starRingEnd ℂ),hG.map_mem (starRingAut (R := ℂ)) T.property⟩) := rfl

theorem polynomialConjugation_involutive : Function.Involutive (polynomialConjugation hG d) := by
  intro p
  apply Subtype.ext
  funext T
  change star (star (p.val (barPoint hG (barPoint hG T)))) = p.val T
  rw [barPoint_barPoint,star_star]

theorem polynomialConjugation_integral {p : groupPolynomials G d} (hp : p ∈ integralPolynomials G d) :
    polynomialConjugation hG d p = p := by
  apply Subtype.ext
  funext T
  have h := integral_equivariant G d hG ⟨p,hp⟩ (starRingAut (R := ℂ)) T
  change p.val (barPoint hG T) = star (p.val T) at h
  change star (p.val (barPoint hG T)) = p.val T
  rw [h,star_star]

theorem polynomialConjugation_column (B : Mat r) (i : Word r d 1) :
    polynomialConjugation hG d (flagMap G B d (Pi.single i 1)) =
      flagMap G (B.map (starRingEnd ℂ)) d (Pi.single i 1) := by
  apply Subtype.ext
  change barFunction hG (matrixFunction G d ((rho d 1 B).mulVec (Pi.single i 1))) =
    matrixFunction G d ((rho d 1 (B.map (starRingEnd ℂ))).mulVec (Pi.single i 1))
  rw [barFunction_matrix,rho_conj,Matrix.mulVec_single_one,Matrix.mulVec_single_one]
  rfl

end
end ZilberPink.Coordinates.Jets
