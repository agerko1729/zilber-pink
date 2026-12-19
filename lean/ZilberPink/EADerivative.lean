import ZilberPink.ENAction
import ZilberPink.EAInverse

/-!
# The differential of the action on endomorphisms

In row and column coordinates it acts by commutator.
-/

namespace ZilberPink.Coordinates.EndHodge

open scoped Matrix.Norms.Elementwise

variable {r : ℕ}

noncomputable def pairLinear : Mat r →ₗ[ℂ] Mat r →ₗ[ℂ] Mat (r * r) :=
  LinearMap.mk₂ ℂ pair
    (by intro x y z; ext i j; exact add_mul _ _ _)
    (by intro c x y; ext i j; exact mul_assoc _ _ _)
    (by intro x y z; ext i j; exact mul_add _ _ _)
    (by intro c x y; ext i j; exact mul_left_comm _ _ _)

noncomputable def pairContinuous : Mat r →L[ℂ] Mat r →L[ℂ] Mat (r * r) :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp pairLinear)

theorem analytic_action_at {B : Mat r} (hB : B.det ≠ 0) :
    AnalyticAt ℂ action B :=
  (pairContinuous.analyticAt_bilinear _).comp (analyticAt_id.prod (analytic_inv_frame_at hB))

/-- Matrix of the bracket with X on the endomorphism space. -/
def ad (X : Mat r) : Mat (r * r) := pair X 1 - pair 1 X

theorem deriv_action_one (X : Mat r) : fderiv ℂ action 1 X = pair X 1 - pair 1 X :=
  deriv_bilinear_inverse pairContinuous X

theorem fderiv_action_apply (X : Mat r) : fderiv ℂ action 1 X = ad X :=
  deriv_action_one X

end ZilberPink.Coordinates.EndHodge
