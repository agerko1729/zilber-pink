import ZilberPink.HiggsScalarDerivation
import ZilberPink.ZOTangent

/-!
# Arithmetic derivations respect the tangent equations of every finite complex tuple
-/

namespace ZilberPink.ArithmeticDerivation

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates

open Specialization MvPolynomial
local notation "K" => algebraicClosure ℚ ℂ
variable {n : ℕ} (x : Vec n)

def evaluate : ArithmeticDerivation →ₗ[ℂ] Vec n where
  toFun δ := δ ∘ x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem polynomial_differential (δ : ArithmeticDerivation) (p : MvPolynomial (Fin n) K) :
    fderiv ℂ (fun z => MvPolynomial.eval z (MvPolynomial.map (algebraMap K ℂ) p)) x (evaluate x δ) =
      δ (MvPolynomial.eval x (MvPolynomial.map (algebraMap K ℂ) p)) := by
  have ha (q : MvPolynomial (Fin n) K) : DifferentiableAt ℂ (fun z => MvPolynomial.eval z (MvPolynomial.map (algebraMap K ℂ) q)) x :=
    (AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp analyticAt_id) _).differentiableAt
  induction p using MvPolynomial.induction_on with
  | C c => simp only [map_C,eval_C,δ.map_algebraMap,fderiv_const_apply,ContinuousLinearMap.zero_apply]
  | add p q hp hq =>
    simp only [map_add,fderiv_fun_add (ha p) (ha q),ContinuousLinearMap.add_apply,hp,hq]
  | mul_X p j hp =>
    let L := ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Fin n => ℂ) j
    have hd : DifferentiableAt ℂ (fun z : Vec n => z j) x := L.differentiableAt
    have he : fderiv ℂ (fun z : Vec n => z j) x (evaluate x δ) = δ (x j) := by
      change fderiv ℂ L x (evaluate x δ) = _
      rw [L.fderiv]
      rfl
    simp only [map_mul,map_X,eval_X,fderiv_fun_mul (ha p) hd,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply,hp,he,δ.leibniz]

theorem lies_in_tangent (δ : ArithmeticDerivation) : evaluate x δ ∈ relationTangent x := by
  apply (mem_relationTangent _ _).mpr
  intro q hq he
  obtain ⟨p,rfl⟩ := Chow.exists_algebraic_lift hq
  rw [polynomial_differential,he,map_zero]
end
end ZilberPink.ArithmeticDerivation
