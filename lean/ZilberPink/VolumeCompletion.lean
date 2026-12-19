import ZilberPink.VolumeApproximate
import Mathlib.Topology.MetricSpace.Completion

/-!
# The squared-distance midpoint inequality in the completion of a shifted lattice
-/

namespace ZilberPink.Transport

open Function Set Filter
open scoped Topology
noncomputable section

namespace Volume

variable {X : Type*} [Lattice X] (V : Volume X)

open Trace.Rectangle UniformSpace

/-- Any dense realization of the integrated gains in a complete
    pseudometric space has midpoints satisfying the CN inequality. -/
theorem hasMidpoints {Y : Type*} [PseudoMetricSpace Y] [CompleteSpace Y] {f : X → Y}
    (hf : ∀ a b, dist (f a) (f b)^2 = V.E a b) (hd : DenseRange f) : HasMidpoints Y :=
  hasMidpoints_of_doubleTest hd (V.doubleTest hf)

/-- The metric completion built by Mathlib for the bounded lattice
    with its canonical pseudometric. -/
theorem completion :
    letI := V.metric
    HasMidpoints (Completion X) := by
  letI := V.metric
  refine V.hasMidpoints ?_ Completion.denseRange_coe
  intro a b
  rw [Completion.dist_eq]
  exact V.dist_sq a b

end Volume

end
end ZilberPink.Transport
