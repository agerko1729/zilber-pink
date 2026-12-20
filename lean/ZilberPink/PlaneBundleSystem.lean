import ZilberPink.PlaneBundlePartition
import ZilberPink.CauchySpotTest

/-!
# A compactly supported derivative system for the atlas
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

namespace Cutoffs

variable (P : Cutoffs A)

abbrev Index := P.ι × Fin r

def coefficient (i j : P.Index) (z : ℂ) :=
  D (P.g i.1) z * (P.dual j.1 z * A.tr (P.idx j.1) (P.idx i.1) z j.2 i.2)

theorem coefficient_test (i j : P.Index) : P.coefficient i j ∈ tests plane := by
  let d : Scalar := ⟨_,(P.smooth i.1).W plus,P.deriv_compact _⟩
  refine cut_germ (fun z => P.dual j.1 z * A.tr (P.idx j.1) (P.idx i.1) z j.2 i.2) d (fun z hz => ?_)
  by_cases hj : z ∈ A.U (P.idx j.1)
  · exact (P.dual_smooth _ _).mul (smooth_analytic (A.entry _ _ hj (P.deriv_supported _ hz) _ _))
  refine (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq ?_
  filter_upwards [P.dual_zero hj] with t ht
  exact mul_eq_zero_of_left ht _

def system : Coeff plane P.Index := fun i j => ⟨_,P.coefficient_test i j⟩

def family (a : A.ι) (k : Fin r) : Fields P.Index :=
  fun i z => P.g i.1 z * A.tr a (P.idx i.1) z k i.2

end Cutoffs

end PlaneBundle
end
end ZilberPink.Coordinates
