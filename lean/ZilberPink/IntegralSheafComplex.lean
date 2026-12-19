import ZilberPink.IntegralSheafOverlap
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Data.Complex.Basic

/-!
# Complexification of the integral stalks by extension of scalars
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open TopologicalSpace CategoryTheory Opposite

namespace LatticeSheaf

variable {B : TopCat.{0}} {r : ℕ}

open scoped TensorProduct
open Module

abbrev ComplexStalk (S : B.Presheaf AddCommGrpCat.{0}) (x : B) := ℂ ⊗[ℤ] (S.stalk x : Type)

namespace Marking

variable {S : B.Presheaf AddCommGrpCat.{0}} {U : Opens B} (P : Marking S r U) {x : B} (h : x ∈ U)

def integralBasis : Basis (Fin r) ℤ (S.stalk x) := (Pi.basisFun ℤ (Fin r)).map (P.fiber h)

def complexCoordinates : ComplexStalk S x ≃ₗ[ℂ] (Fin r → ℂ) :=
  ((P.integralBasis h).baseChange ℂ).equivFun

theorem complexCoordinates_tmul (z : ℂ) (u : S.stalk x) (j : Fin r) :
    P.complexCoordinates h (z ⊗ₜ[ℤ] u) j = ((P.fiber h).symm u j : ℂ) * z := by
  change (((P.integralBasis h).baseChange ℂ).repr (z ⊗ₜ[ℤ] u)) j = _
  rw [Basis.baseChange_repr_tmul,zsmul_eq_mul]
  simp [integralBasis]

end Marking

namespace Frames

variable {S : B.Presheaf AddCommGrpCat.{0}} (F : Frames S r) {i j x : B} (hi : x ∈ F.U i) (hj : x ∈ F.U j)

theorem integral_change (v : S.stalk x) :
    (F.change i j x).mulVec (((F.marking j).fiber hj).symm v) = ((F.marking i).fiber hi).symm v := by
  apply ((F.marking i).fiber hi).injective
  rw [F.agrees i j x hi hj,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

theorem complex_change (v : ComplexStalk S x) :
    ((F.change i j x).map (Int.castRingHom ℂ)).mulVec ((F.marking j).complexCoordinates hj v) =
      (F.marking i).complexCoordinates hi v := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | add v w hv hw => rw [map_add,Matrix.mulVec_add,hv,hw,map_add]
  | tmul z v =>
    ext k
    have hh := congrFun (F.integral_change hi hj v) k
    simp only [Matrix.mulVec,dotProduct,Matrix.map_apply,Marking.complexCoordinates_tmul,← mul_assoc,
      ← Finset.sum_mul]
    congr 1
    simp only [Matrix.mulVec,dotProduct] at hh
    change ∑ t, (F.change i j x k t : ℂ) * (((F.marking j).fiber hj).symm v t : ℂ) = _
    exact_mod_cast hh

end Frames

end LatticeSheaf
end
end ZilberPink.Coordinates
