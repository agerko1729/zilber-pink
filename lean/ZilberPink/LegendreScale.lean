import ZilberPink.LegendreTransition

/-!
# Normalization by the algebraic prefactors in the elliptic charts
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

namespace Patch

variable {z : ℂ}

def scale : Patch → ℂ → ℂ
  | middle, _ => 1
  | left, z => (Complex.sqrt (1-z))⁻¹
  | right, z => Complex.I / Complex.sqrt z

private theorem right_slit (h : z ∈ right.region) : z ∈ Complex.slitPlane := by
  have hr := domain_left (S_left h)
  exact S_S z ▸ (show S (S z) ∈ Complex.slitPlane from hr)

theorem scale_ne (i : Patch) (h : z ∈ i.region) : i.scale z ≠ 0 := by
  cases i
  · exact one_ne_zero
  · exact inv_ne_zero (sqrt_ne (domain_left h))
  · exact div_ne_zero Complex.I_ne_zero (sqrt_ne (right_slit h))

theorem analytic_scale (i : Patch) (h : z ∈ i.region) : AnalyticAt ℂ i.scale z := by
  have hf {w : ℂ} (hw : w ∈ Complex.slitPlane) : AnalyticAt ℂ Complex.sqrt w :=
    Complex.differentiableOn_sqrt.analyticAt (Complex.isOpen_slitPlane.mem_nhds hw)
  cases i
  · exact analyticAt_const
  · exact ((hf (domain_left h)).comp analytic_S).inv (sqrt_ne (domain_left h))
  · exact analyticAt_const.div (hf (right_slit h)) (sqrt_ne (right_slit h))

def b (i : Patch) (z : ℂ) := i.scale z * K (i.arg z)

theorem b_ne (i : Patch) (h : z ∈ i.region) : i.b z ≠ 0 :=
  mul_ne_zero (i.scale_ne h) (K_ne (i.lands h).1)

theorem analytic_b (i : Patch) (h : z ∈ i.region) : AnalyticAt ℂ i.b z :=
  (i.analytic_scale h).mul ((analytic_K (i.lands h).1).comp (i.analytic_arg h))

def sol (i : Patch) (z : ℂ) : Fin 2 → ℂ := ![i.value z * i.b z,i.b z]

theorem analytic_sol (i : Patch) (h : z ∈ i.region) (j : Fin 2) :
    AnalyticAt ℂ (fun w => i.sol w j) z := by
  fin_cases j
  · exact (i.analytic_value h).mul (i.analytic_b h)
  · exact i.analytic_b h

end Patch
end
end ZilberPink.Legendre
