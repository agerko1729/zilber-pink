import Mathlib.Analysis.Calculus.Deriv.Prod
import ZilberPink.UpperChartsLegendre
import ZilberPink.ACXInverse
import ZilberPink.ACXEnds

/-!
# A logarithmic frame at zero, one and infinity

Scaling the second column by the parameter gives the Euler derivative.
In the inverse matrix equation both coefficients are simple fractions
with constant rational residue matrices.
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates UpperCharts

open scoped Matrix.Norms.Frobenius

def eulerScale (z : ℂ) : Mat 2 := !![1,0;0,z]

def eulerFrame (f : ℂ → Vec 2) (z : ℂ) : Mat 2 := legendreFrame f z * eulerScale z

def residueZero : Mat 2 := !![0,0;-1,0]
def residueOne : Mat 2 := !![0,1/4;0,1]

def eulerSystem (c : ℂ) (z : ℂ) : Mat 2 := (z-c)⁻¹ • residueZero + (z-(c+1))⁻¹ • residueOne

theorem logCoefficients (c : ℂ) (F : Finset ℂ) : Fuchsian.LogCoefficients F (eulerSystem c) :=
  (Fuchsian.LogCoefficients.pole c residueZero).add (Fuchsian.LogCoefficients.pole (c+1) residueOne)

theorem logarithmicEnds (c : ℂ) (F : Finset ℂ) : Fuchsian.LogarithmicEnds F (eulerSystem c) :=
  (logCoefficients c F).logarithmicEnds

theorem eulerSystem_shift (c z : ℂ) : eulerSystem 0 (z-c) = eulerSystem c z := by
  simp only [eulerSystem,sub_zero,zero_add,sub_sub]

variable {f : ℂ → Vec 2} {z : ℂ}

theorem det_eulerFrame (h : (legendreFrame f z).det ≠ 0) (h₀ : z ≠ 0) : (eulerFrame f z).det ≠ 0 := by
  rw [eulerFrame,Matrix.det_mul]
  exact mul_ne_zero h (by simpa [eulerScale,Matrix.det_fin_two] using h₀)

private theorem matrix_deriv {F : ℂ → Mat 2} {T : Mat 2}
    (h : ∀ i j, HasDerivAt (fun t => F t i j) (T i j) z) : HasDerivAt F T z := by
  let p : (Fin 2 × Fin 2 → ℂ) →ₗ[ℂ] Mat 2 :=
    { toFun := fun u i j => u (i,j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hh : HasDerivAt (fun t (s : Fin 2 × Fin 2) => F t s.1 s.2) (fun s => T s.1 s.2) z :=
    hasDerivAt_pi.mpr fun s => h s.1 s.2
  exact (LinearMap.toContinuousLinearMap p).hasFDerivAt.comp_hasDerivAt z hh

private theorem scale_deriv (z : ℂ) : HasDerivAt eulerScale !![0,0;0,1] z := by
  apply matrix_deriv
  intro i j
  fin_cases i <;> fin_cases j
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_id _

private theorem system_change (h₀ : z ≠ 0) (h₁ : z ≠ 1) :
    system z * eulerScale z + !![0,0;0,1] = eulerScale z * (-eulerSystem 0 z) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [system,eulerSystem,residueZero,residueOne,eulerScale,Matrix.mul_apply,Fin.sum_univ_two] <;>
    field_simp [h₀,sub_ne_zero.mpr h₁,sub_ne_zero.mpr h₁.symm] <;> ring

theorem euler_derivative (hf : AnalyticAt ℂ f z) (ho : LegendreODE f z)
    (h₀ : z ≠ 0) (h₁ : z ≠ 1) :
    HasDerivAt (eulerFrame f) (eulerFrame f z * (-eulerSystem 0 z)) z := by
  have hh := matrix_deriv (deriv_legendreFrame hf ho h₀ h₁)
  apply (hh.fun_mul (scale_deriv z)).congr_deriv
  rw [mul_assoc,← mul_add,system_change h₀ h₁,← mul_assoc]
  rfl

theorem inverse_euler_derivative (hf : AnalyticAt ℂ f z) (ho : LegendreODE f z)
    (hd : (legendreFrame f z).det ≠ 0) (h₀ : z ≠ 0) (h₁ : z ≠ 1) :
    HasDerivAt (fun t => (eulerFrame f t)⁻¹) (eulerSystem 0 z * (eulerFrame f z)⁻¹) z := by
  have hn := det_eulerFrame hd h₀
  apply (Fuchsian.inverse_derivative (euler_derivative hf ho h₀ h₁) hn).congr_deriv
  rw [neg_mul,← mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn),one_mul,neg_neg]

end
end ZilberPink.Legendre
