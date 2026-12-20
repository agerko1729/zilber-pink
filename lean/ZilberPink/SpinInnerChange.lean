import ZilberPink.SpinInnerMoving
import ZilberPink.SpinGlobalGauge
import ZilberPink.SpinJetSolution

/-!
# Change of marking for the arithmetic discrepancy and the highest column
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates
open scoped Matrix.Norms.Frobenius
open Matrix AffineLine PlaneVariation
variable {r : ℕ} {P : Finset ℂ} {V : Variation (model P) r} {A : ℂ → Mat r}

open Infinitesimal
variable (δ : ArithmeticDerivation) (e : RationalChange r) {F B G : ℂ → Mat r} {x : ℂ}

theorem arithVel_right (hf : DifferentiableAt ℂ F x) :
    arithVel δ (fun t => F t*e.v) x = arithVel δ F x * e.v := by
  have hn : arithVel δ (fun _ => e.v) x = 0 := by
    erw [arithVel,deriv_const,smul_zero,sub_zero]
    ext i j
    obtain ⟨q,hq⟩ := e.v_rat i j
    change δ (e.v i j) = 0
    rw [←hq];exact δ.kills (isAlgebraic_algebraMap q)
  rw [arithVel_mul δ hf (differentiableAt_const _),hn,mul_zero,add_zero]

theorem discrepancy_remark (he : G =ᶠ[𝓝 x] (fun t => F t*e.v)) (hf : AnalyticAt ℂ F x) :
    discrepancy δ G B =ᶠ[𝓝 x] fun t => e.act (discrepancy δ F B t) := by
  have hv : e.v⁻¹ = e.l := inv_eq_left_inv e.lv
  filter_upwards [he.eventuallyEq_nhds,hf.eventually_analyticAt] with t ht hu
  rw [discrepancy,arithVel_congr δ ht,arithVel_right δ e hu.differentiableAt,ht.eq_of_nhds,
    Matrix.mul_inv_rev,hv,discrepancy,RationalChange.act,←mul_assoc (B t),←sub_mul]
  simp only [mul_assoc]

theorem highColumn_remark (g : RationalChange 3) {F G : ℂ → Mat 3}
    (he : G =ᶠ[𝓝 x] (fun t => F t*g.v)) (j : Fin 3) :
    highColumn j G =ᶠ[𝓝 x] fun t => g.l.mulVec (highColumn j F t) := by
  have hv : g.v⁻¹ = g.l := inv_eq_left_inv g.lv
  filter_upwards [he] with t ht
  rw [highColumn,ht,Matrix.mul_inv_rev,hv]
  rfl

end
end ZilberPink.Fuchsian.SpinSquare
