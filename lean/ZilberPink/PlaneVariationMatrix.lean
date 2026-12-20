import ZilberPink.PlaneBundleFrame
import ZilberPink.ACXEnds

/-! Matrix germs in the Frobenius norm. -/

namespace ZilberPink.Coordinates.PlaneVariation

open Filter Matrix
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {d : ℕ} {F : ℂ → Mat d} {z : ℂ}

private theorem entries (F : ℂ → Mat d) :
    F = fun t => ∑ i, ∑ j, F t i j • (Matrix.single i j 1 : Mat d) := by
  funext t
  simp only [Matrix.smul_single,smul_eq_mul,mul_one]
  exact Matrix.matrix_eq_sum_single _

theorem analytic_entries (h : ∀ i j, AnalyticAt ℂ (fun t => F t i j) z) : AnalyticAt ℂ F z := by
  rw [entries F]
  exact Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ =>
    (h i j).smul analyticAt_const

theorem meromorphic_entries (h : ∀ i j, MeromorphicAt (fun t => F t i j) z) : MeromorphicAt F z := by
  rw [entries F]
  exact MeromorphicAt.fun_sum fun i _ => MeromorphicAt.fun_sum fun j _ =>
    (h i j).smul (MeromorphicAt.const _ _)

theorem frobenius_analytic (h : (open scoped Matrix.Norms.Elementwise in AnalyticAt ℂ F z)) :
    AnalyticAt ℂ F z := by
  apply analytic_entries
  open scoped Matrix.Norms.Elementwise in
    exact fun i j => analyticAt_pi_iff.mp (analyticAt_pi_iff.mp h i) j

end
end ZilberPink.Coordinates.PlaneVariation
