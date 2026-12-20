import ZilberPink.PlaneBundleCover
import ZilberPink.CauchyTestGerm

/-!
# Multiplication and analyticity of frame transitions
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open scoped Matrix.Norms.Elementwise

namespace PlaneBundle

open RiemannCover CauchySystem Metric
open scoped ContDiff
variable {r : ℕ} {A : Atlas r}

namespace Atlas

variable (A : Atlas r) (i j k : A.ι) {z : ℂ}

def tr (z : ℂ) := (A.B i z)⁻¹ * A.B j z

theorem product (hj : z ∈ A.U j) : A.tr i j z * A.tr j k z = A.tr i k z := by
  unfold tr
  rw [mul_assoc,← mul_assoc (A.B j z),Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (A.basis j z hj)),one_mul]

theorem self (hi : z ∈ A.U i) : A.tr i i z = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (A.basis i z hi))

theorem entry (hi : z ∈ A.U i) (hj : z ∈ A.U j) (l m : Fin r) :
    AnalyticAt ℂ (fun t => A.tr i j t l m) z :=
  analyticAt_pi_iff.mp (analyticAt_pi_iff.mp (A.transition i j z hi hj) l) m

end Atlas

end PlaneBundle
end
end ZilberPink.Coordinates
