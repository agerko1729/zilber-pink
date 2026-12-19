import ZilberPink.MidpointDyadic
import ZilberPink.MetricFamilyMidpoint

/-!
# Radial dyadic rescaling inside a pointed ultralimit
-/

namespace ZilberPink.Trace.Rectangle

open Function Set Filter
open scoped Topology
noncomputable section

open Transport
namespace HasMidpoints

variable {X : Type} [MetricSpace X] (H : HasMidpoints X) (a : X)

@[instance_reducible]
def scaled (X : Type) [MetricSpace X] (n : ℕ) : PseudoMetricSpace X where
  dist x y := (2:ℝ)^n*dist x y
  dist_self x := by rw [dist_self,mul_zero]
  dist_comm x y := by rw [dist_comm]
  dist_triangle x y z := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (dist_triangle _ _ _) (by positivity)

def zoom : MetricFamily ℕ where
  X _ := X
  metric := scaled X
  base _ := a
  l := Ultrafilter.of atTop

def logPoint (x : X) : (zoom a).Point := ⟨fun n => H.point a n x,dist a x, .of_forall fun n => by
  change (2:ℝ)^n * dist (H.point a n x) a ≤ dist a x
  rw [dist_comm _ a,H.radial_point]⟩

theorem log_limit (x y : X) :
    Tendsto (H.radial a x y) (zoom a).l (𝓝 (dist (H.logPoint a x) (H.logPoint a y))) :=
  (zoom a).limit _ _

theorem log_dist (x y : X) : dist (H.logPoint a x) (H.logPoint a y) ≤ dist x y :=
  le_of_tendsto (H.log_limit a x y) (.of_forall fun n => H.radial_le a x y n)

theorem continuous_logPoint : Continuous (H.logPoint a) :=
  Metric.continuous_iff.mpr fun x ε he => ⟨ε,he,fun y hy => (H.log_dist a y x).trans_lt hy⟩

theorem log_origin (x : X) : dist (zoom a).origin (H.logPoint a x) = dist a x :=
  tendsto_nhds_unique ((zoom a).limit _ _) (tendsto_const_nhds.congr' (.of_forall fun n =>
    (H.radial_point a x n).symm))

end HasMidpoints
end
end ZilberPink.Trace.Rectangle
