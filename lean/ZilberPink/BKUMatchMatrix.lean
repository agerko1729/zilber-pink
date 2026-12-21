import ZilberPink.ArithmeticRetractHorizontal

/-!
# Analytic and differential operations on rectangular matrices
-/

namespace ZilberPink.CurveMatch

open Function Set Filter
open scoped Topology
noncomputable section

open Fuchsian.Retract
open scoped Matrix.Norms.Frobenius

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {z : E}
    {r n m : ℕ} {F : E → Rect n r} {G : E → Rect r m}

def entry (i : Fin n) (j : Fin r) : Rect n r →L[ℂ] ℂ :=
  (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap

theorem analytic_matrix (h : ∀ i j, AnalyticAt ℂ (fun t => F t i j) z) : AnalyticAt ℂ F z := by
  let p : (Fin n × Fin r → ℂ) →ₗ[ℂ] Rect n r :=
    { toFun := fun v i j => v (i,j), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have he : AnalyticAt ℂ (fun t (k : Fin n × Fin r) => F t k.1 k.2) z :=
    analyticAt_pi_iff.mpr fun k => h k.1 k.2
  exact (p.toContinuousLinearMap.analyticAt _).comp he

theorem analytic_mul (hf : AnalyticAt ℂ F z) (hg : AnalyticAt ℂ G z) :
    AnalyticAt ℂ (fun t => F t * G t) z := by
  apply analytic_matrix
  intro i j
  have h (k : Fin r) : AnalyticAt ℂ (fun t => F t i k * G t k j) z :=
    (((entry i k).analyticAt _).comp hf).mul (((entry k j).analyticAt _).comp hg)
  change AnalyticAt ℂ (fun t => ∑ k, F t i k * G t k j) z
  exact Finset.analyticAt_fun_sum _ fun k _ => h k

end
end ZilberPink.CurveMatch
