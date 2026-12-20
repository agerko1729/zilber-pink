import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import ZilberPink.SchneiderOperator
import ZilberPink.UpperChartsQuadratic

/-!
# Algebraic coordinates on a rescaled Weierstrass curve
-/

namespace ZilberPink.Schneider

open Legendre.AtInfinity Legendre.CuspBalance Polynomial Filter
open scoped Topology
noncomputable section

structure Curve where
  L : PeriodPair
  w : ℂ
  first : L.ω₁ = 1
  positive : 0 < L.ω₂.im
  nonCM : ¬Coordinates.UpperCharts.QuadraticSlope L.ω₂
  hw : w ≠ 0
  algebraic₂ : IsAlgebraic ℚ (L.g₂*w^4)
  algebraic₃ : IsAlgebraic ℚ (L.g₃*w^6)

namespace Curve

variable (D : Curve)

def tau : ℂ := D.L.ω₂
def G : ℂ := D.L.g₂*D.w^4
def H : ℂ := D.L.g₃*D.w^6
def xFn (z : ℂ) := D.w^2*D.L.weierstrassP z
def yFn (z : ℂ) := D.w^3*D.L.derivWeierstrassP z

def cubic := C 4 * X^3 - C D.G * X - C D.H

def equation (β : ℂ) := C ((β/D.w)^2) * D.cubic

theorem cubic_ne : D.cubic ≠ 0 := by
  have h : D.cubic.natDegree = 3 := by unfold cubic; compute_degree!
  exact ne_zero_of_natDegree_gt (show 0 < D.cubic.natDegree by omega)

theorem equation_degree (β : ℂ) : (D.equation β).natDegree ≤ 3 := by unfold equation cubic; compute_degree!

theorem equation_ne {β : ℂ} (hβ : β ≠ 0) : D.equation β ≠ 0 :=
  mul_ne_zero (C_ne_zero.mpr (pow_ne_zero _ (div_ne_zero hβ D.hw))) D.cubic_ne

variable {z : ℂ}

theorem x_analytic (h : z ∉ D.L.lattice) : AnalyticAt ℂ D.xFn z :=
  analyticAt_const.mul (D.L.analyticOnNhd_weierstrassP z h)

theorem y_analytic (h : z ∉ D.L.lattice) : AnalyticAt ℂ D.yFn z :=
  analyticAt_const.mul (D.L.analyticOnNhd_derivWeierstrassP z h)

theorem x_deriv (h : z ∉ D.L.lattice) : HasDerivAt D.xFn (D.yFn z/D.w) z := by
  have he := ((D.L.analyticOnNhd_weierstrassP z h).differentiableAt.hasDerivAt).const_mul (D.w^2)
  rw [D.L.deriv_weierstrassP] at he
  exact he.congr_deriv (by unfold yFn; field_simp [D.hw])

theorem cubic_eval (h : z ∉ D.L.lattice) : D.yFn z ^ 2 = D.cubic.eval (D.xFn z) := by
  simp only [yFn,xFn,mul_pow,D.L.derivWeierstrassP_sq _ h,cubic,eval_sub,eval_mul,eval_C,eval_X,eval_pow,G,H]
  ring

theorem x_neg (z : ℂ) : D.xFn (-z) = D.xFn z := by simp only [xFn,D.L.weierstrassP_neg]
theorem y_neg (z : ℂ) : D.yFn (-z) = -D.yFn z := by simp only [yFn,D.L.derivWeierstrassP_neg,mul_neg]

theorem x_add (z : ℂ) {a : ℂ} (ha : a ∈ D.L.lattice) : D.xFn (z+a) = D.xFn z :=
  congrArg (D.w^2 * ·) (D.L.weierstrassP_add_coe z ⟨a,ha⟩)

def line (u β z : ℂ) := D.xFn (u+β*z)

theorem line_zero (u β : ℂ) : D.line u β 0 = D.xFn u := by simp [line]

theorem line_analytic {u β : ℂ} (h : u+β*z ∉ D.L.lattice) : AnalyticAt ℂ (D.line u β) z :=
  (D.x_analytic h).comp_of_eq (show AnalyticAt ℂ (fun t => u+β*t) z from
    analyticAt_const.add (analyticAt_const.mul analyticAt_id)) rfl

theorem line_deriv {u β : ℂ} (h : u+β*z ∉ D.L.lattice) :
    HasDerivAt (D.line u β) (D.yFn (u+β*z) * (β/D.w)) z :=
  ((D.x_deriv h).comp z (((hasDerivAt_id' z).const_mul β).const_add u)).congr_deriv (by ring)

theorem line_sq {u β : ℂ} (h : u+β*z ∉ D.L.lattice) :
    (deriv (D.line u β) z)^2 = (D.equation β).eval (D.line u β z) := by
  rw [(D.line_deriv h).deriv,mul_pow,D.cubic_eval h,equation,eval_mul,eval_C,mul_comm]
  rfl

end Curve
end
end ZilberPink.Schneider
