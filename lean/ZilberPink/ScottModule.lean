import ZilberPink.ScottMatrices
import ZilberPink.ScottSmith
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Finite presentations for polynomial actions on a fixed vector space
-/

namespace ZilberPink.Scott

open Module Function Polynomial
noncomputable section

variable {K : Type} [Field K] {r : ℕ}

abbrev PolyModule (A : Mat K r) := AEval' (Matrix.toLinAlgEquiv' A)

local instance polynomialAction (A : Mat K r) :
    @Module (Polynomial K) (PolyModule A) _ (AEval.instAddCommGroup _).toAddCommMonoid :=
  AEval.instModulePolynomial _

private theorem presentation (A : Mat K r) :
    ∃ F : (Fin r → Polynomial K) →ₗ[Polynomial K] PolyModule A, Surjective F := by
  classical
  let b := (Pi.basisFun K (Fin r)).map (AEval'.of (Matrix.toLinAlgEquiv' A))
  let c := Pi.basisFun (Polynomial K) (Fin r)
  let F := c.constr (Polynomial K) b
  refine ⟨F,fun y => ?_⟩
  refine ⟨∑ i, C (b.repr y i) • c i,?_⟩
  simp only [map_sum,map_smul,F,Basis.constr_basis,AEval.C_smul,b.sum_repr]

theorem code_of_annihilator {I : Type} (A : I → Mat K r) (q : Polynomial K)
    (hq : q ≠ 0) (ha : ∀ i, aeval (A i) q = 0) :
    ∃ (T : Type) (_ : Finite T) (f : I → T), ∀ i j, f i = f j →
      Nonempty (PolyModule (A i) ≃ₗ[Polynomial K] PolyModule (A j)) := by
  classical
  have hs (i : I) (x : PolyModule (A i)) : q • x = 0 := by
    apply (AEval'.of (Matrix.toLinAlgEquiv' (A i))).symm.injective
    rw [AEval.of_symm_smul,aeval_algHom_apply,ha,map_zero,zero_smul,map_zero]
  choose F hF using fun i => presentation (A i)
  choose J G hG hJ using fun i => @diagonal_presentation (Polynomial K) _ _ _ r
    (PolyModule (A i)) (AEval.instAddCommGroup _) (AEval.instModulePolynomial _) (F i) (hF i) q (hs i)
  haveI : Finite {I : Ideal (Polynomial K) // q ∈ I} := (finite_ideals hq).to_subtype
  refine ⟨Fin r → {I : Ideal (Polynomial K) // q ∈ I},inferInstance,J,fun i j he => ?_⟩
  have hk : (G i).ker = (G j).ker := by ext x; rw [hJ,hJ,he]
  exact ⟨((G i).quotKerEquivOfSurjective (hG i)).symm.trans
    ((Submodule.quotEquivOfEq _ _ hk).trans ((G j).quotKerEquivOfSurjective (hG j)))⟩

end
end ZilberPink.Scott
