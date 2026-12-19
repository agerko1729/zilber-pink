import ZilberPink.LieInclusion
import ZilberPink.MTQuotientGroup

/-!
# Rational Hodge quotients take the source grading to the target grading
-/

namespace ZilberPink.Coordinates

open scoped Matrix.Norms.Elementwise
noncomputable section

variable {r s : ℕ} {w : ℤ} {a : Fin r → ℤ} {b : Fin s → ℤ} {B : Mat r} {C : Mat s}

private theorem circle_flow_deriv (w : ℤ) (a : Fin r → ℤ) (B : Mat r) :
    HasDerivAt (torusFlow w a B Complex.I) (Complex.I • grade w a B) 0 := by
  rw [← torusFlow_deriv_I]
  exact hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j =>
    (torusFlow_analyticAt w a B Complex.I 0 i j).differentiableAt.hasDerivAt

theorem MTQuotient.Compatible.l_grade {P : MTQuotient r s} (h : P.Compatible w a B b C) :
    P.l (grade w a B) = grade w b C := by
  let F := P.l.toContinuousLinearMap.restrictScalars ℝ
  have he : F ∘ torusFlow w a B Complex.I = torusFlow w b C Complex.I :=
    funext fun t => h.l_torusOperator (Complex.exp_ne_zero _)
  have hd := F.hasFDerivAt.comp_hasDerivAt 0 (circle_flow_deriv w a B)
  rw [he] at hd
  have ht := hd.unique (circle_flow_deriv w b C)
  change P.l (Complex.I • grade w a B) = _ at ht
  rw [map_smul] at ht
  exact smul_right_injective _ Complex.I_ne_zero ht

end
end ZilberPink.Coordinates
