import ZilberPink.StepFrameProjector
import ZilberPink.ACIDual

/-!
# Filtration projection contracts the squared Hodge norm
-/

namespace ZilberPink.Coordinates.JointCusp.StepFrame

open Function Set Filter
open scoped Topology
noncomputable section

open Matrix SplitAnalytic
variable {r : ℕ} {w : ℤ} (a : Fin r → ℤ) (τ : Equiv.Perm (Fin r)) (p : ℤ) (L : Mat r)

open DiskMetric

theorem component_proj {B : Mat r} (hb : B.det ≠ 0) (v : Vec r) (q : ℤ) :
    hodgeComponent a B ((projector a B p).mulVec v) q =
      if p ≤ q then hodgeComponent a B v q else 0 := by
  have he : B⁻¹.mulVec ((projector a B p).mulVec v) =
      (select a p).mulVec (B⁻¹.mulVec v) := by
    rw [mulVec_mulVec,projector,op,← mul_assoc,← mul_assoc,nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hb),
      one_mul,mulVec_mulVec]
    rfl
  rw [hodgeComponent,he]
  by_cases hp : p ≤ q
  · rw [if_pos hp,hodgeComponent]
    apply congrArg B.mulVec
    funext i
    by_cases hi : a i = q <;> simp [hi,select,mulVec_diagonal,above,hp]
  rw [if_neg hp,← mulVec_zero B]
  apply congrArg B.mulVec
  funext i
  by_cases hi : a i = q <;> simp [hi,select,mulVec_diagonal,above,hp]

theorem contraction {Q : Matrix (Fin r) (Fin r) ℚ} {B : Mat r} (hB : Polarized w a Q B) (v : Vec r) :
    sq w a Q B ((projector a B p).mulVec v) ≤ sq w a Q B v := by
  simp only [DiskMetric.sq,MetricCompact.quadratic,weilForm,weil_metric_formula hB,Complex.re_sum]
  refine Finset.sum_le_sum fun q _ => ?_
  rw [component_proj a p hB.basis]
  by_cases hp : p ≤ q
  · rw [if_pos hp]
  rw [if_neg hp]
  by_cases hv : hodgeComponent a B v q = 0
  · rw [hv]
  simpa [pairing] using (hB.positive q _ (hodgeComponent_mem a B v q) hv).le
end
end ZilberPink.Coordinates.JointCusp.StepFrame
