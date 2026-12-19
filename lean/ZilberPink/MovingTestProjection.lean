import ZilberPink.FAProjector
import ZilberPink.ADATest
import ZilberPink.Filtered

/-! # Projected ranks of a holomorphic family of filtrations -/

namespace ZilberPink.Coordinates.WeightEstimate

open Matrix SplitAnalytic Module
open scoped Matrix.Norms.Elementwise

noncomputable section

variable {r : ℕ} (a : Fin r → ℤ) (p : ℤ) {B : Mat r}

def projectStep (B : Mat r) : Vec r →L[ℂ] Vec r :=
  (projector a B p).mulVecLin.toContinuousLinearMap

theorem projectStep_range (hd : B.det ≠ 0) :
    (projectStep a p B).toLinearMap.range = stepSpace a B p := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact FixedPart.projection_mem a B p x
  exact fun v hv => ⟨v,projector_fixes a B hd p hv⟩

theorem rank_projectStep (hd : B.det ≠ 0) (J : Vec r →ₗ[ℂ] Vec r) :
    (finrank ℂ (J.comp (projectStep a p B).toLinearMap).range : ℤ) =
      Filtered.rank J.ker (stepSpace a B p) := by
  rw [LinearMap.range_comp,projectStep_range a p hd]
  have h := Filtered.map_add_kernel J (stepSpace a B p)
  unfold Filtered.rank
  omega

theorem analytic_projectStep (hd : B.det ≠ 0) : AnalyticAt ℂ (projectStep a p) B := by
  let L : Mat r →ₗ[ℂ] (Vec r →L[ℂ] Vec r) :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp Matrix.toLin'.toLinearMap
  have h : AnalyticAt ℂ (fun T : Mat r => projector a T p) B := by
    have hh : AnalyticAt ℂ (fun T : Mat r => T) B := analyticAt_id
    refine analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr fun j => ?_
    simp only [projector,op,Matrix.mul_apply]
    refine Finset.analyticAt_fun_sum _ fun l _ => ?_
    refine AnalyticAt.fun_mul ?_ (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp (analytic_inv_frame_at hd) l) j)
    exact Finset.analyticAt_fun_sum _ fun k _ =>
      (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hh i) k).fun_mul analyticAt_const
  exact (L.toContinuousLinearMap.analyticAt _).comp h

end
end ZilberPink.Coordinates.WeightEstimate
