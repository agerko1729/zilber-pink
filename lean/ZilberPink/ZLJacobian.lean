import ZilberPink.ZLWords
import ZilberPink.Base
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Completing a Jacobian and replacing one row

The columns of its adjugate are polynomial vector fields.
Differentiation along one of them replaces the corresponding
row of the Jacobian determinant.
-/

namespace ZilberPink.Precision.Locus

open MvPolynomial Separation Coordinates
noncomputable section

variable {n : ℕ}

def gradient (p : JetRing n) (x : Vec n) : Vec n :=
  fun i => eval x (pderiv i p)

theorem differential (p : JetRing n) (x v : Vec n) :
    fderiv ℂ (fun z => eval z p) x v = gradient p x ⬝ᵥ v := by
  have ha (q : JetRing n) : DifferentiableAt ℂ (fun z => eval z q) x :=
    (AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp analyticAt_id) q).differentiableAt
  unfold gradient dotProduct
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    simp only [map_add,add_mul,Finset.sum_add_distrib,fderiv_fun_add (ha p) (ha q),
      ContinuousLinearMap.add_apply,hp,hq]
  | mul_X p j hp =>
    have hd := (analyticAt_pi_iff.mp (analyticAt_id (𝕜 := ℂ) (z := x)) j).differentiableAt
    change DifferentiableAt ℂ (fun z : Vec n => z j) x at hd
    have he : fderiv ℂ (fun z : Vec n => z j) x v = v j := by
      change fderiv ℂ (ContinuousLinearMap.proj (R := ℂ) j) x v = _
      rw [ContinuousLinearMap.fderiv]
      rfl
    simp only [pderiv_mul,map_add,map_mul,eval_X,add_mul,Finset.sum_add_distrib,
      fderiv_fun_mul (ha p) hd,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      smul_eq_mul,hp,he]
    have hh : (∑ i, eval x p * eval x (pderiv i (X j)) * v i) = eval x p * v j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        rw [pderiv_X_of_ne hij.symm,map_zero,mul_zero,zero_mul]
      · simp
    rw [hh,add_comm,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring

def jac (p : PolyField n) : Matrix (Fin n) (Fin n) (JetRing n) := fun i j => pderiv j (p i)

def atPoint (p : PolyField n) (x : Vec n) : Matrix (Fin n) (Fin n) ℂ := (eval x).mapMatrix (jac p)

def values (p : PolyField n) (x : Vec n) : Vec n := fun i => eval x (p i)

def fields (p : PolyField n) (i : Fin n) : PolyField n := (jac p).adjugate.col i

theorem analytic_values (p : PolyField n) (x : Vec n) : AnalyticAt ℂ (values p) x :=
  analyticAt_pi_iff.mpr fun i => AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp analyticAt_id) (p i)

theorem fderiv_values (p : PolyField n) (x v : Vec n) :
    fderiv ℂ (values p) x v = (atPoint p x).mulVec v := by
  ext i
  have he := differential (p i) x v
  change fderiv ℂ (fun z => values p z i) x v = _ at he
  rw [fderiv_apply (analytic_values p x).differentiableAt] at he
  exact he

theorem atPoint_vars (x : Vec n) : atPoint X x = 1 := by
  ext i j
  change eval x (pderiv j (X i)) = (1 : Matrix (Fin n) (Fin n) ℂ) i j
  by_cases he : i = j
  · subst j; simp
  simp [pderiv_X_of_ne he,he]

theorem atPoint_update (p : PolyField n) (x : Vec n) (i : Fin n) (q : JetRing n) :
    atPoint (Function.update p i q) x = (atPoint p x).updateRow i (gradient q x) := by
  ext j k
  change eval x (pderiv k (Function.update p i q j)) = _
  by_cases h : j = i
  · subst j; simp [gradient]
  rw [Function.update_of_ne h,Matrix.updateRow_ne h]
  rfl

theorem field_value (p : PolyField n) (x : Vec n) (i : Fin n) :
    values (fields p i) x = (atPoint p x).adjugate.col i :=
  congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M.col i) ((eval x).map_adjugate (jac p))

theorem eval_lieDerivative (A : PolyField n) (q : JetRing n) (x : Vec n) :
    eval x (lieDerivative A q) = gradient q x ⬝ᵥ values A x := by
  simp only [lieDerivative,map_sum,map_mul,gradient,values,dotProduct,mul_comm]

theorem det_update (p : PolyField n) (x : Vec n) (i : Fin n) (q : JetRing n) :
    (atPoint (Function.update p i q) x).det = eval x (lieDerivative (fields p i) q) := by
  rw [atPoint_update,← Matrix.cramer_transpose_apply,Matrix.cramer_eq_adjugate_mulVec,
    ← Matrix.adjugate_transpose,eval_lieDerivative,field_value,dotProduct_comm]
  rfl

end
end ZilberPink.Precision.Locus
