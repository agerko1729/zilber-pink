import ZilberPink.ABVTorus

/-!
# Right translation on polynomial functions of a group

Restriction intertwines right translation with the
padded tensor action. The split torus thus acts by
characters on the adapted generators of the quotient.
-/

namespace ZilberPink.Coordinates.Jets

open Tensor Set
noncomputable section

variable {r : ℕ} {G : Set (Mat r)} (hG : RationalGroup G) (d : ℕ)

private def shift (A : G) : groupPolynomials G d →ₗ[ℂ] (G → ℂ) :=
  LinearMap.pi fun T : G => (LinearMap.proj (⟨T.val*A.val,hG.mul_mem _ T.property _ A.property⟩ : G)).comp
    (groupPolynomials G d).subtype

private theorem shift_mem (A : G) (p : groupPolynomials G d) : shift hG d A p ∈ groupPolynomials G d := by
  obtain ⟨v,rfl⟩ := polynomialMap_surjective G d p
  have h : shift hG d A (polynomialMap G d v) = matrixFunction G d ((rho d 1 A.val).mulVec v) :=
    funext fun T => (matrixFunction_translate G d A.val v T (hG.mul_mem _ T.property _ A.property)).symm
  rw [h]
  exact matrixFunction_mem _ _ _

def rightTranslation (A : G) : Module.End ℂ (groupPolynomials G d) :=
  (shift hG d A).codRestrict _ (shift_mem hG d A)

theorem rightTranslation_apply (A : G) (p : groupPolynomials G d) (T : G) :
    (rightTranslation hG d A p).val T = p.val ⟨T.val*A.val,hG.mul_mem _ T.property _ A.property⟩ := rfl

theorem rightTranslation_polynomialMap (A : G) (v : Tensor.Inputs r d) :
    rightTranslation hG d A (polynomialMap G d v) = polynomialMap G d ((rho d 1 A.val).mulVec v) :=
  Subtype.ext (funext fun T =>
    (matrixFunction_translate G d A.val v T (hG.mul_mem _ T.property _ A.property)).symm)

variable {w : ℤ} {a : Fin r → ℤ} {B : Mat r} (hB : B.det ≠ 0) (ht : pointGroup w a B ⊆ G)

def firstTranslation {u : ℂ} (hu : u ≠ 0) : Module.End ℂ (groupPolynomials G d) :=
  rightTranslation hG d ⟨splitOperator w a B u 1,ht (splitTorus_le_pointGroup w a B hB ⟨u,1,hu,one_ne_zero,rfl⟩)⟩

theorem firstTranslation_column {u : ℂ} (hu : u ≠ 0) (i : Word r d 1) :
    firstTranslation hG d hB ht hu (flagMap G B d (Pi.single i 1)) =
      u^firstIndex a i • flagMap G B d (Pi.single i 1) := by
  have h : (Matrix.diagonal (fun j => u^firstIndex a j)).mulVec (Pi.single i 1) =
      u^firstIndex a i • Pi.single i 1 := by
    funext j
    rw [Matrix.mulVec_diagonal]
    by_cases he : j = i
    · subst j; simp
    · simp [he]
  rw [firstTranslation,flagMap,LinearMap.comp_apply,rightTranslation_polynomialMap]
  change polynomialMap G d ((rho d 1 (splitOperator w a B u 1)).mulVec
    ((rho d 1 B).mulVec (Pi.single i 1))) = _
  rw [Matrix.mulVec_mulVec,rho_split_first a d w hB hu,← Matrix.mulVec_mulVec,h,Matrix.mulVec_smul,map_smul]
  rfl

end
end ZilberPink.Coordinates.Jets
