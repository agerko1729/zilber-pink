import ZilberPink.MidpointDyadic
import ZilberPink.MetricFamilyMidpoint

/-!
# Ordinary radial limit and midpoint inequality in the rescaled space
-/

/-!
## Radial dyadic rescaling inside a pointed ultralimit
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

/-! ## Midpoints in the radial limit -/

namespace ZilberPink.Trace.Rectangle

open Function Set Filter
open scoped Topology
noncomputable section

open Transport
namespace HasMidpoints

variable {X : Type} [MetricSpace X] (H : HasMidpoints X) (a : X)

theorem log_converges (x y : X) :
    Tendsto (H.radial a x y) atTop (𝓝 (dist (H.logPoint a x) (H.logPoint a y))) := by
  have ht := H.log_limit a x y
  have hl : ((zoom a).l : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  apply tendsto_order.mpr
  constructor
  · intro r hr
    refine Eventually.of_forall fun n => hr.trans_le (le_of_tendsto ht ?_)
    exact ((eventually_ge_atTop n).filter_mono hl).mono fun _ hn => H.radial_anti a x y hn
  intro r hr
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hr)).exists
  exact (eventually_ge_atTop n).mono fun _ h => (H.radial_anti a x y h).trans_lt hn

include H in
theorem zoom_midpoints : HasMidpoints (zoom a).Point := by
  apply (zoom a).hasMidpoints_of_mids
  intro n
  change @HasMidpoints X (scaled X n)
  intro x y
  refine ⟨H.half x y,fun z => ?_⟩
  have h := mul_le_mul_of_nonneg_left (H.mid x y z) (sq_nonneg ((2:ℝ)^n))
  change 4*((2:ℝ)^n*dist (H.half x y) z)^2 + ((2:ℝ)^n*dist x y)^2 ≤
    2*(((2:ℝ)^n*dist x z)^2+((2:ℝ)^n*dist y z)^2)
  linarith only [h]

end HasMidpoints
end
end ZilberPink.Trace.Rectangle
