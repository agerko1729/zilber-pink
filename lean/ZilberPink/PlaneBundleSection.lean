import ZilberPink.PlaneBundleEquation
import ZilberPink.CauchyLocalValue

/-!
# Holomorphic sections in all charts from a single bounded distribution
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

variable (T : Current P.system) {a b : A.ι} {z : ℂ}

def entries (a : A.ι) (z : ℂ) : Vec r := fun k => T.value (P.family a k) z

theorem entries_change (ha : z ∈ A.U a) (hb : z ∈ A.U b) :
    P.entries T a z = (A.tr a b z).mulVec (P.entries T b z) := by
  funext k
  refine T.value_change (fun j t => A.tr a b t k j) (P.family b) (fun j => A.entry a b ha hb k j)
    (P.solves_near k ha) (fun j => P.solves_near j hb) (fun i => ?_)
  filter_upwards [(A.opened b).mem_nhds hb] with t ht
  unfold family
  rw [← A.product a b (P.idx i.1) ht,Matrix.mul_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

def assemble (z : ℂ) : Vec r :=
  (A.B (A.covers z).choose z).mulVec (P.entries T (A.covers z).choose z)

theorem coord_assemble (ha : z ∈ A.U a) : A.coord a (P.assemble T) z = P.entries T a z := by
  rw [Atlas.coord,assemble,Matrix.mulVec_mulVec]
  exact (P.entries_change T ha (A.covers z).choose_spec).symm

theorem holomorphic : A.Holomorphic (P.assemble T) := by
  intro a z hz
  have hm : AnalyticAt ℂ (P.entries T a) z :=
    AnalyticAt.pi fun k => T.analytic_value (P.solves_near k hz)
  exact hm.congr (Filter.Eventually.mono ((A.opened a).mem_nhds hz) fun _ h => (P.coord_assemble T h).symm)

end Cutoffs

end PlaneBundle
end
end ZilberPink.Coordinates
