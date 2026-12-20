import ZilberPink.LineJetOperation
import ZilberPink.ODCriterion
import ZilberPink.GaugeLineConjugate

/-! Raising the two input indices of the bracket turns it into a tensor
of order three. The matrix used to raise the indices is a separate tensor. -/

namespace ZilberPink.Fuchsian.FilteredLine.LineJet

open Coordinates Matrix
open scoped Matrix
noncomputable section

variable {r : ℕ} {x : ℂ} {A : Data r}

def formTensor (Q : Mat r) : OrbitDescent.Copies (Fin r) (Fin 2) Unit :=
  fun _ w => Q (w 0) (w 1)

def operationTensor (A : Data r) (x : ℂ) (Q : Mat r) : OrbitDescent.Copies (Fin r) (Fin 3) Unit :=
  fun _ w => bracket A x (Q.col (w 1)) (Q.col (w 2)) (w 0)

private def word₂ : Fin r × Fin r ≃ (Fin 2 → Fin r) where
  toFun t := ![t.1,t.2]
  invFun w := (w 0,w 1)
  left_inv _ := rfl
  right_inv _ := by funext i; fin_cases i <;> rfl

private def word₃ : Fin r × Fin r × Fin r ≃ (Fin 3 → Fin r) where
  toFun t := ![t.1,t.2.1,t.2.2]
  invFun w := (w 0,w 1,w 2)
  left_inv _ := rfl
  right_inv _ := by funext i; fin_cases i <;> rfl

theorem form_action (M Q : Mat r) (i j : Fin r) :
    OrbitDescent.act M (formTensor Q) () ![i,j] = (M*(Q*Mᵀ)) i j := by
  change (∑ w : Fin 2 → Fin r, (∏ t : Fin 2, M (![i,j] t) (w t)) * Q (w 0) (w 1)) = _
  rw [← word₂.sum_comp,Fintype.sum_prod_type]
  simp only [Fin.prod_univ_two,Matrix.mul_apply,transpose_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  change (M i s * M j t) * Q s t = M i s * (Q s t * M j t)
  ring

theorem operation_action (M Q : Mat r) (i j k : Fin r) :
    OrbitDescent.act M (operationTensor A x Q) () ![i,j,k] =
      M.mulVec (bracket A x ((Q*Mᵀ).col j) ((Q*Mᵀ).col k)) i := by
  change (∑ w : Fin 3 → Fin r, (∏ t : Fin 3, M (![i,j,k] t) (w t)) *
    bracket A x (Q.col (w 1)) (Q.col (w 2)) (w 0)) =
      M.mulVec (bracket A x (Q.mulVec (M j)) (Q.mulVec (M k))) i
  rw [← word₃.sum_comp,columns Q (M j),columns Q (M k),bracket_sum]
  simp only [Fintype.sum_prod_type,Fin.prod_univ_three,mulVec,dotProduct,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun u _ => ?_
  change (M i s * M j t * M k u) * bracket A x (Q.col t) (Q.col u) s =
      M i s * (M j t * M k u * bracket A x (Q.col t) (Q.col u) s)
  ring

theorem form_conjugate (σ : ArithmeticAut) (Q : Mat r) :
    OrbitDescent.conjugate σ (formTensor Q) = formTensor (Q.map σ) := rfl

theorem operation_conjugate (σ : ArithmeticAut) (Q : Mat r) (hx : IsAlgebraic ℚ x) :
    OrbitDescent.conjugate σ (operationTensor A x Q) = operationTensor (act A σ) x (Q.map σ) := by
  funext u w
  have h := bracket_acted (A := A) σ x (Q.col (w 1)) (Q.col (w 2))
  rw [σ.fix hx] at h
  exact (congrFun h (w 0)).symm

end
end ZilberPink.Fuchsian.FilteredLine.LineJet
