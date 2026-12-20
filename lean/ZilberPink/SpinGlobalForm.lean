import ZilberPink.SpinGlobalGauge
import ZilberPink.SpinGlobalRemoval
import ZilberPink.FlatFormVariation
import ZilberPink.HCSimilitude

/-!
# The trace primitive supplied by the polarization

The form is an invertible horizontal gauge to the dual
equation. The trace of its logarithmic arithmetic velocity
has derivative minus twice the trace of the arithmetic
velocity of the connection.
-/

namespace ZilberPink.Fuchsian.Infinitesimal

open Filter Coordinates Matrix LogDegree
open scoped Topology Matrix.Norms.Frobenius
noncomputable section
variable {r : ℕ} {P : Finset ℂ} {A B G : ℂ → Mat r} (δ : ArithmeticDerivation) {t : ℂ}

def TracePrimitive (P : Finset ℂ) (A : ℂ → Mat r) : Prop :=
  ∃ b : ℂ → ℂ, ∀ t ∉ P, HasDerivAt b (A t).trace t

theorem trace_gauge (hg : Horizontal P A B G) (hr : Regular P G) (ht : t ∉ P)
    (ha : DifferentiableAt ℂ A t) (hb : DifferentiableAt ℂ B t) (hn : (G t).det ≠ 0) :
    HasDerivAt (fun u => (arithVel δ G u * (G u)⁻¹).trace) ((arithVel δ B t).trace - (arithVel δ A t).trace) t := by
  have he := (gauge_velocity δ hg hr ht ha hb hn).trace
  apply he.congr_deriv
  rw [trace_sub,trace_mul_comm (G t * _),← mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn),one_mul]

private theorem dual_deriv (ha : DifferentiableAt ℂ A t) :
    HasDerivAt (FlatForm.dual A) (-(deriv A t).transpose) t := by
  let T : Mat r →L[ℂ] Mat r := LinearMap.toContinuousLinearMap
    { toFun := transpose, map_add' := transpose_add, map_smul' := fun _ _ => rfl }
  exact (T.hasFDerivAt.comp_hasDerivAt t ha.hasDerivAt).neg

theorem arithVel_dual (ha : DifferentiableAt ℂ A t) :
    arithVel δ (FlatForm.dual A) t = -(arithVel δ A t).transpose := by
  erw [arithVel,arithVel,(dual_deriv ha).deriv]
  ext i j
  change δ (-(A t j i)) - δ t * (-(deriv A t j i)) = -(δ (A t j i) - δ t * deriv A t j i)
  rw [map_neg]
  ring

variable {V : Variation (AffineLine.model P) r} {d : Fin r → ℤ}

theorem tracePrimitive_fitted (C : Realization V A) (h : Fitted P A d) : TracePrimitive P (arithVel δ A) := by
  let G := FlatForm.form C
  refine ⟨fun u => (arithVel δ G u * (G u)⁻¹).trace / (-2),fun t ht => ?_⟩
  have ha := (C.analytic_connection ht).differentiableAt
  have hn : (G t).det ≠ 0 := by
    let x := AffineLine.of t ht
    have he := congrArg Matrix.det (FlatForm.recovered C ht)
    have hi : (FlatForm.Q V x).det ≠ 0 := (V.polarized x x (V.covers x)).form_unit.ne_zero
    intro hk
    change (FlatForm.form C t).det = 0 at hk
    rw [Matrix.det_mul,Matrix.det_mul,hk,mul_zero,zero_mul] at he
    exact hi he.symm
  have he := trace_gauge δ (FlatForm.horizontal C) (FlatForm.regular C h) ht ha (dual_deriv ha).differentiableAt hn
  refine (he.div_const (-2)).congr_deriv ?_
  rw [arithVel_dual δ ha,trace_neg,trace_transpose]
  ring

end
end ZilberPink.Fuchsian.Infinitesimal
