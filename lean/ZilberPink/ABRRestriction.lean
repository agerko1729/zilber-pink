import ZilberPink.ABRMonomial
import ZilberPink.ABRPower

/-!
# Restriction from the padded tensor representation

Multiply by the matrix on the left, then take the
trace. This map intertwines the tensor action with
right translation of polynomial functions.
-/

namespace ZilberPink.Coordinates.Tensor

open MvPolynomial Jets Set
noncomputable section

variable {r : ℕ}

abbrev Inputs (r d : ℕ) := Word r d 1 → ℂ

def diagonalSum (r d : ℕ) : Inputs r d →ₗ[ℂ] ℂ :=
  ∑ i : Slot r d, LinearMap.proj (fun _ => (i,i))

def matrixFunction (G : Set (Mat r)) (d : ℕ) : Inputs r d →ₗ[ℂ] (G → ℂ) :=
  LinearMap.pi fun T : G => (diagonalSum r d).comp (rho d 1 T.val).mulVecLin

variable (G : Set (Mat r)) (d : ℕ)

theorem matrixFunction_apply (v : Inputs r d) (T : G) :
    matrixFunction G d v T = diagonalSum r d ((rho d 1 T.val).mulVec v) := rfl

theorem matrixFunction_translate (A : Mat r) (v : Inputs r d) (T : G) (h : T.val * A ∈ G) :
    matrixFunction G d ((rho d 1 A).mulVec v) T = matrixFunction G d v ⟨T.val*A,h⟩ := by
  rw [matrixFunction_apply,matrixFunction_apply,Matrix.mulVec_mulVec,← rho_mul]

theorem matrixFunction_single (i : Word r d 1) (T : G) :
    matrixFunction G d (Pi.single i 1) T = act d T.val (i 0).2 (i 0).1 := by
  rw [matrixFunction_apply,Matrix.mulVec_single_one]
  simp [diagonalSum,rho,Plucker.power,Stack.block]

private def variableAt : Option (Fin r) → Option (Fin r) → MvPolynomial (Fin (r*r)) ℂ
  | none, none => 1
  | some i, some j => X (finProdFinEquiv (i,j))
  | _, _ => 0

theorem matrixFunction_mem (v : Inputs r d) : matrixFunction G d v ∈ groupPolynomials G d := by
  let Q := (groupPolynomials G d).comap (matrixFunction G d)
  have hs (i : Word r d 1) : Pi.single i 1 ∈ Q := by
    let f := fun j => variableAt ((i 0).2 j) ((i 0).1 j)
    have hf : (∏ j, f j).totalDegree ≤ d := by
      have hb (a b : Option (Fin r)) : (variableAt a b).totalDegree ≤ 1 := by
        cases a <;> cases b <;> simp [variableAt]
      apply (totalDegree_finsetProd ..).trans
      exact (Finset.sum_le_sum (fun j _ => hb _ _)).trans_eq (by simp)
    change matrixFunction G d _ ∈ groupPolynomials G d
    refine ⟨_,(mem_restrictTotalDegree _ _ _).mpr hf,funext fun T => ?_⟩
    rw [evaluateOn_apply,matrixFunction_single,map_prod]
    have he (a b : Option (Fin r)) : eval (EndHodge.pack T.val) (variableAt a b) = pad T.val a b := by
      cases a <;> cases b <;> simp [variableAt,pad,EndHodge.pack]
    exact Finset.prod_congr rfl fun _ _ => he _ _
  change v ∈ Q
  rw [← (Pi.basisFun ℂ _).sum_repr v]
  exact Q.sum_mem fun i _ => Q.smul_mem _ (by simpa using hs i)

def polynomialMap : Inputs r d →ₗ[ℂ] groupPolynomials G d :=
  (matrixFunction G d).codRestrict _ (matrixFunction_mem G d)

theorem polynomialMap_monomial (e : exponentSet (r*r) d) :
    ∃ i : Word r d 1, polynomialMap G d (Pi.single i 1) = monomialOn G d e := by
  obtain ⟨i,j,h⟩ := monomial_slot d e.val e.property
  refine ⟨fun _ => (j,i),Subtype.ext (funext fun T => ?_)⟩
  exact (matrixFunction_single G d _ T).trans (h T.val).symm

theorem polynomialMap_surjective : Function.Surjective (polynomialMap G d) := by
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← span_monomialOn G d,Submodule.span_le]
  rintro _ ⟨e,rfl⟩
  obtain ⟨i,h⟩ := polynomialMap_monomial G d e
  exact ⟨_,h⟩

end
end ZilberPink.Coordinates.Tensor
