import ZilberPink.TangentLimit

/-!
# Agreement on short rays determines the tangent distance
-/

namespace ZilberPink.Trace.Rectangle

open Function Set Filter
open scoped Topology
noncomputable section

open Transport
namespace HasMidpoints

variable {X : Type} [MetricSpace X] (H : HasMidpoints X) (a : X)

variable {f g : X → X} (hf : Isometry f) (hg : Isometry g) (he : f a = a) (he' : g a = a)
include hf hg he he'

/-- The cutoff for radial agreement may depend on the test point. -/
theorem log_equal_of_dense {T : Type*} {u : T → X} (hd : DenseRange u)
    (h : ∀ x, ∀ᶠ n in atTop, f (H.point a n (u x)) = g (H.point a n (u x))) (y : X) :
    dist (H.logPoint a (f y)) (H.logPoint a (g y)) = 0 := by
  have hc : Continuous (fun y => dist (H.logPoint a (f y)) (H.logPoint a (g y))) :=
    ((H.continuous_logPoint a).comp hf.continuous).dist ((H.continuous_logPoint a).comp hg.continuous)
  refine hd.induction_on (p := fun i => dist (H.logPoint a (f i)) (H.logPoint a (g i)) = 0)
    y (isClosed_eq hc continuous_const) ?_
  intro x
  apply tendsto_nhds_unique (H.log_converges a (f (u x)) (g (u x)))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h x] with n hn
  rw [radial,← H.point_map a hf he,← H.point_map a hg he',hn,dist_self,mul_zero]

end HasMidpoints
end
end ZilberPink.Trace.Rectangle
