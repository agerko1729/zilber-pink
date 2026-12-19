import ZilberPink.AdjointTraceCriterion
import ZilberPink.SpreadExtension

/-!
# The original character detects rational and completed moving extensions in a faithful spread
-/

namespace ZilberPink.Coordinates.FaithfulSpread

open Trace Arithmetic
noncomputable section

variable {A : ModelObj} {z : A.X} (D : FaithfulSpread A z) {r : ℕ} {V : Variation A.M r}
    (E : V.MonodromySplit A.smooth z)

theorem finite_moving_iff : D.FiniteTraceOrbit E.moving.variation ↔ D.FiniteTraceOrbit V := by
  rw [D.finite_iff_completed,D.finite_iff_completed]
  apply E.finite_dyadic_moving_iff
  intro b
  exact (D.completed_exact.continuous_action (completedMap_continuous _)).comp
    (f := fun a => (b,a)) (continuous_const.prodMk continuous_id)

theorem rational_extension_iff_original : D.HasRationalExtension E ↔ D.FiniteTraceOrbit V :=
  (D.finite_iff_rational_extension E).symm.trans (D.finite_moving_iff E)

theorem dyadic_extension_iff_original : D.HasDyadicExtension E ↔ D.FiniteTraceOrbit V :=
  (D.finite_iff_dyadic_extension E).symm.trans (D.finite_moving_iff E)

end
end ZilberPink.Coordinates.FaithfulSpread
