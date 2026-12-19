import ZilberPink.VolumeRoot
import ZilberPink.ThresholdOptimization

/-!
# The distance defined by the normalized valuation
-/

namespace ZilberPink.Transport

open Function Set Filter
open scoped Topology
noncomputable section

namespace Volume

variable {X : Type*} [Lattice X] (V : Volume X)

/-- The pseudometric is defined by the symmetric integrated gain.
    Metric completion identifies any points at zero distance. -/
@[instance_reducible]
def metric : PseudoMetricSpace X where
  dist x y := Real.sqrt (V.E x y)
  dist_self x := by rw [V.E_self,Real.sqrt_zero]
  dist_comm x y := by rw [V.E_symm]
  dist_triangle x y z := by
    apply optimize_split (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    intro a b ha hb hab
    simp only [Real.sq_sqrt (V.E_nonneg _ _)]
    exact V.split_sq x y z ha hb hab

theorem dist_sq (x y : X) :
    letI := V.metric
    dist x y ^ 2 = V.E x y := Real.sq_sqrt (V.E_nonneg x y)

end Volume

end
end ZilberPink.Transport
