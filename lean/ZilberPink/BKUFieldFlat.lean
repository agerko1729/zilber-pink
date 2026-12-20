import ZilberPink.BKUFieldOde

/-!
# Returning a varying de Rham column to a flat frame
-/

namespace ZilberPink.Coordinates.FieldTransport

open Function Set Filter
open scoped Topology
noncomputable section

open Specialization Matrix
variable {m n d r : ℕ}

variable {a : Vec m → Mat r} {b : Vec m → Vec r}

def inverseColumn (a : Vec m → Mat r) (b : Vec m → Vec r) (t : Vec m) : Vec r :=
  (a t)⁻¹.mulVec (b t)

variable (ha : ∀ i j, AnalyticAt ℂ (fun t => a t i j) 0) (hb : AnalyticAt ℂ b 0)
    (hd : (a 0).det ≠ 0)

include ha hb hd in
theorem analytic_inverseColumn : AnalyticAt ℂ (inverseColumn a b) 0 := by
  apply analyticAt_pi_iff.mpr
  intro i
  exact Finset.analyticAt_fun_sum Finset.univ fun j _ =>
    (analytic_inverse_frame ha hd i j).fun_mul (analyticAt_pi_iff.mp hb j)

include ha hd in
theorem recovered : (fun t => (a t).mulVec (inverseColumn a b t)) =ᶠ[𝓝 0] b := by
  filter_upwards [(analytic_det_frame ha).continuousAt.eventually_ne hd] with t ht
  rw [inverseColumn,mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ht),one_mulVec]

include ha hb hd in
/-- In a direction where the flat coordinates have zero speed, the
column has the same speed as the horizontal column through its center. -/
theorem speed_of_flat (v : Vec m) (h : fderiv ℂ (inverseColumn a b) 0 v = 0) :
    fderiv ℂ b 0 v = fderiv ℂ (CovariantRow.column a (inverseColumn a b 0)) 0 v := by
  let u := inverseColumn a b
  have hu := analytic_inverseColumn ha hb hd
  have hu' (k : Fin r) : fderiv ℂ (fun t => u t k) 0 v = 0 := by
    rw [fderiv_apply hu.differentiableAt]
    exact congrFun h k
  have hc := CovariantRow.analytic_column ha (u 0)
  ext j
  rw [←show fderiv ℂ (fun t => b t j) 0 v = fderiv ℂ b 0 v j from
    DFunLike.congr_fun (fderiv_apply hb.differentiableAt j) v,
    ←show fderiv ℂ (fun t => CovariantRow.column a (u 0) t j) 0 v =
      fderiv ℂ (CovariantRow.column a (u 0)) 0 v j from
    DFunLike.congr_fun (fderiv_apply hc.differentiableAt j) v]
  rw [CovariantRow.derivative_column ha]
  have he : (fun t => ∑ k, a t j k * u t k) =ᶠ[𝓝 0] fun t => b t j :=
    (recovered (b:=b) ha hd).mono fun _ ht => congrFun ht j
  have hk (i : Fin r) : AnalyticAt ℂ (fun t => u t i) 0 := analyticAt_pi_iff.mp hu i
  rw [←he.fderiv_eq,fderiv_fun_sum (fun k _ => ((ha j k).fun_mul (hk k)).differentiableAt),
    ContinuousLinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [fderiv_fun_mul (ha j k).differentiableAt (hk k).differentiableAt,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,hu']
  simp [derivativeAt,mul_comm]

end
end ZilberPink.Coordinates.FieldTransport
