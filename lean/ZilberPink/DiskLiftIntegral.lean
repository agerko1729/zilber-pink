import ZilberPink.DiskLiftSystem
import ZilberPink.DiskLiftCauchy

/-!
# Absolute integrability at every complex sheet
-/

namespace ZilberPink.Precision.DiskMoments

open Coordinates DiskObstruction
noncomputable section

namespace FieldCover

open FunctionField MeasureTheory Filter
variable {n : ℕ} {L : Type} [Field L] [Algebra (K n) L]

theorem integrable_allowance (P : Distribution n) (p : Polynomial (K n)) :
    Integrable (fun z => allowance p (fun y => arch y z)) P.μ := by
  have h (x : K n) : Integrable (fun z => Real.log ‖arch x z‖) P.μ := by
    by_cases hx : x = 0
    · apply (integrable_const (0:ℝ)).congr
      filter_upwards [arch_ae P] with z hz
      obtain ⟨φ,hφ,-⟩ := hz
      rw [← hφ,hx,map_zero,norm_zero,Real.log_zero]
    exact (arch_log P hx).1
  exact (integrable_const 1).add (integrable_finsetSum _ (fun i _ => (h (p.coeff i)).abs))

namespace System

variable {P : Distribution n} (A : System P L)

theorem measurable_at (i : Fin (Module.finrank (K n) L)) (x : L) : Measurable (fun z => A.σ z i x) :=
  (measurable_pi_apply x).comp ((measurable_pi_apply i).comp A.measurable)

variable [FiniteDimensional (K n) L]

theorem log_integrable (i : Fin (Module.finrank (K n) L)) (x : L) :
    Integrable (fun z => Real.log ‖A.σ z i x‖) P.μ := by
  let p := minpoly (K n) x
  let q := minpoly (K n) x⁻¹
  refine ((integrable_allowance P p).add (integrable_allowance P q)).mono'
    (A.measurable_at i x).norm.log.aestronglyMeasurable ?_
  filter_upwards [A.above] with z hz
  obtain ⟨φ,a,hφ,ha⟩ := hz
  change ‖Real.log ‖A.σ z i x‖‖ ≤ allowance p (fun y => arch y z) + allowance q (fun y => arch y z)
  rw [← funext hφ,← ha,Real.norm_eq_abs,abs_le]
  have hp := a.bound (IsIntegral.of_finite (K n) x) i
  have hq := a.bound (IsIntegral.of_finite (K n) x⁻¹) i
  rw [map_inv₀,norm_inv,Real.log_inv] at hq
  exact ⟨neg_le.mp (hq.trans (le_add_of_nonneg_left (allowance_nonneg _ _))),
    hp.trans (le_add_of_nonneg_right (allowance_nonneg _ _))⟩

end System

end FieldCover
end
end ZilberPink.Precision.DiskMoments
