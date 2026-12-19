import ZilberPink.UpperChartsFrame
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Fundamental matrices of the Legendre equation
-/

namespace ZilberPink.Coordinates

open Filter Set
open scoped Topology
noncomputable section

namespace UpperCharts

def legendreFrame (f : ℂ → Vec 2) (z : ℂ) : Mat 2 :=
  fun i => ![f z i, deriv (fun t => f t i) z]

def LegendreODE (f : ℂ → Vec 2) (z : ℂ) : Prop :=
  ∀ i, z * (1-z) * deriv (deriv (fun t => f t i)) z +
    (1-2*z) * deriv (fun t => f t i) z - f z i/4 = 0

def system (z : ℂ) : Mat 2 := !![0,(4*(z*(1-z)))⁻¹; 1,(2*z-1)*(z*(1-z))⁻¹]

variable {f g : ℂ → Vec 2} {z : ℂ}

theorem analytic_legendreFrame (hf : AnalyticAt ℂ f z) (i j : Fin 2) :
    AnalyticAt ℂ (fun t => legendreFrame f t i j) z := by
  have hi := analyticAt_pi_iff.mp hf i
  fin_cases j
  · exact hi
  · exact hi.deriv

theorem deriv_legendreFrame (hf : AnalyticAt ℂ f z) (h : LegendreODE f z)
    (h₀ : z ≠ 0) (h₁ : z ≠ 1) (i j : Fin 2) :
    HasDerivAt (fun t => legendreFrame f t i j) ((legendreFrame f z * system z) i j) z := by
  apply (analytic_legendreFrame hf i j).differentiableAt.hasDerivAt.congr_deriv
  fin_cases j
  · simp [Matrix.mul_apply,Fin.sum_univ_two,legendreFrame,system]
  · simp [Matrix.mul_apply,Fin.sum_univ_two,legendreFrame,system]
    field_simp [h₀,sub_ne_zero.mpr h₁.symm]
    linear_combination 4 * h i

theorem legendreFrame_change (T : Mat 2) (hf : AnalyticAt ℂ f z)
    (he : g =ᶠ[𝓝 z] fun t => T.mulVec (f t)) :
    legendreFrame g z = T * legendreFrame f z := by
  ext i j
  fin_cases j
  · exact congrFun he.self_of_nhds i
  have hi : (fun t => g t i) =ᶠ[𝓝 z] fun t => ∑ k, T i k * f t k :=
    he.mono fun _ h => congrFun h i
  change deriv (fun t => g t i) z = ∑ k, T i k * deriv (fun t => f t k) z
  rw [hi.deriv_eq]
  exact (HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
    (analyticAt_pi_iff.mp hf k).differentiableAt.hasDerivAt.const_mul (T i k)).deriv

theorem det_legendreFrame {τ : ℂ → ℂ} (hf : AnalyticAt ℂ f z) (hτ : AnalyticAt ℂ τ z)
    (he : ∀ᶠ t in 𝓝 z, f t 0 = τ t * f t 1) :
    (legendreFrame f z).det = -deriv τ z * (f z 1)^2 := by
  have hd : deriv (fun t => f t 0) z = deriv τ z * f z 1 + τ z * deriv (fun t => f t 1) z :=
    ((hτ.differentiableAt.hasDerivAt.mul (analyticAt_pi_iff.mp hf 1).differentiableAt.hasDerivAt).congr_of_eventuallyEq he).deriv
  simp only [Matrix.det_fin_two,legendreFrame,Matrix.cons_val_zero,Matrix.cons_val_one,he.self_of_nhds,hd]
  ring

theorem step_one_frame {B : Mat 2} {τ : ℂ} (hn : B.det ≠ 0) (h : B 0 0 = τ * B 1 0) (v : Vec 2) :
    v ∈ step label B 1 ↔ v 0 = τ * v 1 := by
  have hb : B 1 0 ≠ 0 := fun hz => hn (by simp [Matrix.det_fin_two,h,hz])
  constructor
  · rintro ⟨u,hu,rfl⟩
    have hz := hu 1 (by simp [label])
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two,hz,h,mul_assoc]
  intro hv
  refine ⟨![v 1 / B 1 0,0],?_,?_⟩
  · intro i hi
    fin_cases i <;> simp [label] at hi ⊢
  · funext i
    fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two,h,hv,mul_assoc,mul_div_cancel₀ _ hb]

end UpperCharts

end
end ZilberPink.Coordinates
