import ZilberPink.UpperChartsShifted
import ZilberPink.UpperChartsEuler
import ZilberPink.ACXRealization

/-!
# A global logarithmic realization of the shifted elliptic variations
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates UpperCharts

open scoped Matrix.Norms.Frobenius
open AffineLine

namespace Parameter

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n} (A : Parameter M)
    {i j x : X}

theorem euler_overlap (hi : x ∈ A.charts.patch i) (hj : x ∈ A.charts.patch j) :
    (eulerFrame (A.sheet i).sol (A.f x))⁻¹ * A.charts.transport i j x =
      (eulerFrame (A.sheet j).sol (A.f x))⁻¹ := by
  simp only [eulerFrame,Matrix.mul_inv_rev,mul_assoc]
  exact congrArg (fun U : Mat 2 => (eulerScale (A.f x))⁻¹ * U) (A.comparison_transition hi hj)

theorem euler_steps (hi : x ∈ A.charts.patch i) (p : ℤ) :
    step label (eulerFrame (A.sheet i).sol (A.f x)) p = step label (A.variation.H i x) p := by
  let T := eulerFrame (A.sheet i).sol (A.f x)
  have hd : T.det ≠ 0 := det_eulerFrame (A.det_frame hi) (A.nonzero x)
  have h : T 0 0 = A.charts.value i x * T 1 0 := by
    simp [T,eulerFrame,eulerScale,Matrix.mul_apply,Fin.sum_univ_two,legendreFrame,Patch.sol,charts]
  refine same_steps hd (A.variation.polarized _ _ hi).basis ?_ p
  ext v
  exact (step_one_frame hd h v).trans (A.charts.step_variation i x v).symm

end Parameter

variable {F : Finset ℂ} {c : ℂ} (h₀ : c ∈ F) (h₁ : c+1 ∈ F)

def shiftedRealization : Fuchsian.Realization (shifted F c h₀ h₁).variation (eulerSystem c) := by
  let A := shifted F c h₀ h₁
  let C := fun (x : Space F) (z : ℂ) => (eulerFrame (A.sheet x).sol (z-c))⁻¹
  refine ⟨C,fun x => ?_,fun x => ?_,fun x => ?_⟩
  · unfold C
    rw [Matrix.det_nonsing_inv,Ring.inverse_eq_inv]
    exact inv_ne_zero (det_eulerFrame (A.det_frame (A.charts.covers x)) (A.nonzero x))
  · have hm := A.charts.covers x
    have hd := inverse_euler_derivative ((A.sheet x).analytic_solution hm) ((A.sheet x).ode_sol hm)
      (A.det_frame hm) (A.nonzero x) (A.ne_one x)
    have ht : HasDerivAt (fun z : ℂ => z-c) 1 (coord x) := (hasDerivAt_id _).sub_const c
    change HasDerivAt (fun z => (eulerFrame (A.sheet x).sol z)⁻¹)
      (eulerSystem 0 (coord x - c) * C x (coord x)) (coord x - c) at hd
    rw [eulerSystem_shift] at hd
    simpa only [one_smul,Function.comp_def] using hd.scomp (coord x) ht
  · exact (A.charts.openPatch x x (A.charts.covers x)).mono fun y _ hy => A.euler_overlap (A.charts.covers y) hy

theorem shiftedRealization_filtration (x : Space F) (p : ℤ) :
    (shiftedRealization h₀ h₁).filtration x p = step label 1 p := by
  let A := shifted F c h₀ h₁
  let T := eulerFrame (A.sheet x).sol (A.f x)
  have hd : T.det ≠ 0 := det_eulerFrame (A.det_frame (A.charts.covers x)) (A.nonzero x)
  change T⁻¹.mulVec '' step label (A.variation.H x x) p = _
  rw [← A.euler_steps (A.charts.covers x),step,← columnSpace_mul]
  change step label (T⁻¹ * T) p = step label 1 p
  rw [Matrix.nonsing_inv_mul T (isUnit_iff_ne_zero.mpr hd)]

end
end ZilberPink.Legendre
