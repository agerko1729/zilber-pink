import ZilberPink.LegendreAutImplicit

/-!
# Differential equations for two matched period columns
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates UpperCharts

open OrbitDescent.Jet

namespace PlaneGraph

theorem along_first (T : Mat 2) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (h : f 0 ∉ twice) (i : Fin 2) :
    ∀ᶠ t in 𝓝 0, HasDerivAt (fun u => along T f u i 0) (deriv f t * along T f t i 1) t := by
  filter_upwards [(analytic_along T hf h i 0).eventually_analyticAt,equation_along T hf h i 0] with t ht hu
  apply ht.differentiableAt.hasDerivAt.congr_deriv
  rw [hu,coefficient,mul_smul_comm]
  simp [Matrix.mul_apply,Fin.sum_univ_two,system]

structure MatchCurve where
  x : ℂ
  y : ℂ → ℂ
  hx : x ∉ twice
  hy : y 0 ∉ twice
  analytic : AnalyticAt ℂ y 0
  T : Mat 2
  U : Mat 2
  hT : T.det ≠ 0
  hU : U.det ≠ 0
  eqn : ∀ᶠ t in 𝓝 0, wedge (along T (fun z => x+z) t) (along U y t) = 0

namespace MatchCurve

variable (C : MatchCurve)

def z (t : ℂ) := C.x+t
def A := along C.T C.z
def B := along C.U C.y

theorem hz : C.z 0 ∉ twice := by simpa only [z,add_zero] using C.hx
theorem analytic_z : AnalyticAt ℂ C.z 0 := analyticAt_const.add analyticAt_id
theorem deriv_z (t : ℂ) : deriv C.z t = 1 := ((hasDerivAt_id t).const_add C.x).deriv
theorem analytic_A : AnalyticEntries C.A := analytic_along C.T C.analytic_z C.hz
theorem analytic_B : AnalyticEntries C.B := analytic_along C.U C.analytic C.hy
theorem det_A : (C.A 0).det ≠ 0 := by
  rw [A,along,Matrix.det_mul]
  exact mul_ne_zero C.hT (det_frame C.hz)
theorem det_B : (C.B 0).det ≠ 0 := by
  rw [B,along,Matrix.det_mul]
  exact mul_ne_zero C.hU (det_frame C.hy)
theorem regular : vertical (C.A 0) (C.B 0) ≠ 0 := vertical_ne C.det_A C.det_B C.eqn.self_of_nhds

theorem speed : deriv C.y =ᶠ[𝓝 0] fun t => vertical (C.B t) (C.A t) / vertical (C.A t) (C.B t) := by
  have ha : AnalyticAt ℂ (fun t => vertical (C.A t) (C.B t)) 0 :=
    ((C.analytic_A 0 0).mul (C.analytic_B 1 1)).sub ((C.analytic_A 1 0).mul (C.analytic_B 0 1))
  have hA (i : Fin 2) : ∀ᶠ t in 𝓝 0, HasDerivAt (fun u => C.A u i 0) (C.A t i 1) t := by
    simpa only [A,C.deriv_z,one_mul] using along_first C.T C.analytic_z C.hz i
  have hB (i : Fin 2) : ∀ᶠ t in 𝓝 0, HasDerivAt (fun u => C.B u i 0) (deriv C.y t * C.B t i 1) t :=
    along_first C.U C.analytic C.hy i
  filter_upwards [ha.continuousAt.eventually_ne C.regular,C.eqn.eventually_nhds,hA 0,hA 1,hB 0,hB 1]
    with t hn he h₀ h₁ k₀ k₁
  have hh := ((h₀.mul k₁).sub (h₁.mul k₀)).unique ((hasDerivAt_const t (0:ℂ)).congr_of_eventuallyEq he)
  rw [eq_div_iff hn]
  unfold vertical
  linear_combination hh

theorem corresponds : Corresponds C.x C.y := by
  let T' := C.U⁻¹ * C.T
  have hT : T'.det ≠ 0 := by
    unfold T'
    rw [Matrix.det_mul,Matrix.det_nonsing_inv,Ring.inverse_eq_inv]
    exact mul_ne_zero (inv_ne_zero C.hU) C.hT
  have he : ∀ᶠ t in 𝓝 0, wedge (along T' C.z t) (along 1 C.y t) = 0 := by
    filter_upwards [C.eqn] with t ht
    have hh := wedge_mul C.U⁻¹ (along C.T C.z t) (along C.U C.y t)
    change wedge (along C.T C.z t) (along C.U C.y t) = 0 at ht
    rw [ht,mul_zero] at hh
    simpa only [along,T',← mul_assoc,Matrix.nonsing_inv_mul C.U (isUnit_iff_ne_zero.mpr C.hU)] using hh
  refine ⟨T',hT,?_⟩
  simpa only [z,add_zero] using (wedge_iff C.analytic_z C.analytic C.hz C.hy T').mp he

end MatchCurve
end PlaneGraph
end
end ZilberPink.Legendre
