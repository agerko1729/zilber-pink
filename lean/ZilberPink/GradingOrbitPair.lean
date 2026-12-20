import ZilberPink.BFList
import ZilberPink.JointGrowthSamples

/-! The orbit gain of a pair needs just the two fibers, with no empty summand. -/

namespace ZilberPink.Coordinates

open Matrix Set Function Filter
open scoped Topology
noncomputable section

namespace JointGrowth

variable {B : ModelObj} {w : ℤ} (W : WeightedVariation B.M w)

theorem samples_singleton (x : B.X) : samples W [x] = W.freeze x :=
  WeightedVariation.empty_plus _

theorem gain_pair (x y : B.X) :
    gain W [x] y = ((W.freeze x).plus W).V.pointOrbitRank y - W.V.pointOrbitRank x := by
  rw [gain_eq, size_eq W [x] x, adjoin, samples_singleton]
  rfl

end JointGrowth

end
end ZilberPink.Coordinates
