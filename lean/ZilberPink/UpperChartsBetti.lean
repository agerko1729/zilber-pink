import ZilberPink.UpperCharts
import ZilberPink.UpperChartsBranchODE
import ZilberPink.LegendreAtlas
import ZilberPink.LegendreLocalRank

/-!
# Comparison with a common moving frame for the elliptic variation
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates UpperCharts

namespace Patch

variable (i : Patch) {z : ℂ} (h : z ∈ i.region)
include h

theorem analytic_solution : AnalyticAt ℂ i.sol z := analyticAt_pi_iff.mpr (i.analytic_sol h)

theorem independent : (legendreFrame i.sol z).det ≠ 0 := by
  rw [det_legendreFrame (i.analytic_solution h) (i.analytic_value h) (.of_forall fun _ => rfl)]
  exact mul_ne_zero (neg_ne_zero.mpr (i.deriv_value_ne h)) (pow_ne_zero _ (i.b_ne h))

end Patch

namespace Parameter

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (A : Parameter M) {i j x : X}

def frame (i x : X) : Mat 2 := legendreFrame (A.sheet i).sol (A.f x)

def comparison (i x : X) : Mat 2 := (A.frame i x)⁻¹

theorem det_frame (hi : x ∈ A.charts.patch i) : (A.frame i x).det ≠ 0 :=
  (A.sheet i).independent hi

theorem det_comparison (hi : x ∈ A.charts.patch i) : (A.comparison i x).det ≠ 0 := by
  rw [comparison,Matrix.det_nonsing_inv,Ring.inverse_eq_inv]
  exact inv_ne_zero (A.det_frame hi)

theorem frame_transition (hi : x ∈ A.charts.patch i) (hj : x ∈ A.charts.patch j) :
    A.frame i x = A.charts.transport i j x * A.frame j x :=
  legendreFrame_change _ ((A.sheet j).analytic_solution hj)
    ((Patch.near_sol_transition hi hj).mono fun _ he => he.symm)

theorem comparison_transition (hi : x ∈ A.charts.patch i) (hj : x ∈ A.charts.patch j) :
    A.comparison i x * A.charts.transport i j x = A.comparison j x := by
  unfold comparison
  calc
    _ = (A.frame i x)⁻¹ * (A.charts.transport i j x * A.frame j x) * (A.frame j x)⁻¹ := by
      rw [mul_assoc,mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (A.det_frame hj)),mul_one]
    _ = _ := by
      rw [← A.frame_transition hi hj,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (A.det_frame hi)),one_mul]

theorem frame_steps (hi : x ∈ A.charts.patch i) (p : ℤ) :
    step label (A.frame i x) p = step label (A.charts.variation.H i x) p := by
  refine same_steps (A.det_frame hi) (A.charts.variation.polarized i x hi).basis ?_ p
  ext v
  exact (step_one_frame (A.det_frame hi) (τ := A.charts.value i x) rfl v).trans (A.charts.step_variation i x v).symm

theorem horizontal_frame {d : ℕ} {g : Vec d → X} (hg : M.Plot g) (hi : g 0 ∈ A.charts.patch i) :
    HorizontalFrame label (A.charts.variation.H i ∘ g) (A.frame i ∘ g) := by
  apply horizontal
  · exact fun j k => (analytic_legendreFrame ((A.sheet i).analytic_solution hi) j k).comp_of_eq (A.analytic d g hg) rfl
  filter_upwards [hg.eventually_of_near (A.charts.openPatch i _ hi)] with t ht
  exact ⟨(A.charts.variation.polarized _ _ ht).basis,A.det_frame ht,A.frame_steps ht 1⟩

end Parameter
end
end ZilberPink.Legendre
