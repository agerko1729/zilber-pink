import ZilberPink.BBTSquareFrame
import ZilberPink.PeriodZero

/-!
# A local section for pairs of elliptic filtration lines
-/

namespace ZilberPink.Legendre.ModularSquare

open Coordinates HodgeSum Set Filter
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

private def idx : Fin 2 → Fin 2 → Fin 4 := ![Fin.castAdd 2,Fin.natAdd 2]

def slopes (B : Mat 4) : Vec 2 := fun i => B (idx i 0) (idx i 0) / B (idx i 1) (idx i 0)

private theorem lower (u : Vec 2) (i : Fin 2) : frame u (idx i 1) (idx i 0) = 1 := by
  fin_cases i
  · exact block_ll _ _ 1 0
  · exact block_rr _ _ 1 0

@[simp] theorem slopes_frame (u : Vec 2) : slopes (frame u) = u := by
  funext i
  rw [slopes,lower,div_one]
  fin_cases i
  · exact block_ll _ _ 0 0
  · exact block_rr _ _ 0 0

private theorem analytic_entry (B : Mat 4) (i j : Fin 4) : AnalyticAt ℂ (fun A : Mat 4 => A i j) B :=
  (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)).analyticAt B

theorem analytic_slopes (u : Vec 2) : AnalyticAt ℂ slopes (frame u) :=
  AnalyticAt.pi fun i => (analytic_entry _ _ _).div (analytic_entry _ _ _) (by rw [lower]; exact one_ne_zero)

private theorem column_eq {B : Mat 4} {v : Vec 2} (h : Displays B v) (i : Fin 2) :
    B (idx i 0) (idx i 0) = v i * B (idx i 1) (idx i 0) := by
  have hj : label (idx i 0) = 1 := by fin_cases i <;> decide
  have hc := column_mem_step label B (idx i 0)
  rw [hj,h.2] at hc
  obtain ⟨hl,hr⟩ := (mem_step (UpperCharts.frame (v 0) 0) (UpperCharts.frame (v 1) 0)
    _ UpperCharts.label UpperCharts.label 1).mp hc
  fin_cases i
  · exact (UpperCharts.step_one _ _ _).mp hl
  · exact (UpperCharts.step_one _ _ _).mp hr

theorem eventually_slopes (u : Vec 2) :
    ∀ᶠ B in 𝓝 (frame u), ∀ v, Displays B v → slopes B = v := by
  have he (i : Fin 2) : ∀ᶠ B in 𝓝 (frame u), B (idx i 1) (idx i 0) ≠ 0 :=
    (analytic_entry _ _ _).continuousAt.eventually_ne (by rw [lower]; exact one_ne_zero)
  filter_upwards [eventually_all.mpr he] with B hB v hv
  exact funext fun i => (div_eq_iff (hB i)).mpr (column_eq hv i)

end
end ZilberPink.Legendre.ModularSquare
