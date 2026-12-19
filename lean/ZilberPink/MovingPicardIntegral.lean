import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UnitInterval

/-!
# The indefinite integral on continuous complex functions on the unit interval
-/

namespace ZilberPink.MovingPicard

open Set Filter Metric
open scoped Topology unitInterval
noncomputable section

abbrev Scalar := C(I,ℂ)

private def extend (f : Scalar) (x : ℝ) : ℂ := f (projIcc 0 1 zero_le_one x)

private theorem cont (f : Scalar) : Continuous (extend f) := f.continuous.comp continuous_projIcc

def primitive (f : Scalar) : Scalar :=
  ⟨fun s => ∫ t in 0..(s:ℝ), extend f t,
    (intervalIntegral.continuous_primitive (cont f).intervalIntegrable 0).comp continuous_subtype_val⟩

theorem norm_primitive_le (f : Scalar) : ‖primitive f‖ ≤ ‖f‖ := by
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun s => ?_
  change ‖∫ t in 0..(s:ℝ), extend f t‖ ≤ _
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖f‖) (fun t _ => f.norm_coe_le_norm _)).trans ?_
  rw [sub_zero,abs_of_nonneg s.2.1]
  exact mul_le_of_le_one_right (norm_nonneg _) s.2.2

private def integralLinear : Scalar →ₗ[ℂ] Scalar where
  toFun := primitive
  map_add' f g := by
    ext s
    change (∫ t in 0..(s:ℝ), extend f t + extend g t) = _
    exact intervalIntegral.integral_add ((cont f).intervalIntegrable _ _) ((cont g).intervalIntegrable _ _)
  map_smul' c f := by
    ext s
    change (∫ t in 0..(s:ℝ), c • extend f t) = _
    exact intervalIntegral.integral_smul _ _

def integrate : Scalar →L[ℂ] Scalar :=
  integralLinear.mkContinuous 1 fun f => by rw [one_mul]; exact norm_primitive_le f

theorem primitive_eq_sub {f : Scalar} {g : ℝ → ℂ} (h : ∀ s : I, HasDerivAt g (f s) s) (s : I) :
    integrate f s = g s - g 0 := by
  change (∫ t in 0..(s:ℝ), extend f t) = _
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ ((cont f).intervalIntegrable _ _)
  intro t ht
  rw [uIcc_of_le s.2.1] at ht
  have ht' : t ∈ I := ⟨ht.1,ht.2.trans s.2.2⟩
  rw [extend,projIcc_of_mem _ ht']
  exact h ⟨t,ht'⟩

end
end ZilberPink.MovingPicard
