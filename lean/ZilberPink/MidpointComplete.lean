import ZilberPink.MidpointDense

/-!
# The midpoint inequality everywhere from a simultaneous test on a dense set
-/

namespace ZilberPink.Trace.Rectangle

open Function Set Filter
open scoped Topology
noncomputable section

variable {X : Type*} [PseudoMetricSpace X]

variable {Y : Type*} {f : Y → X} (hf : DenseRange f)
    (h : ∀ a b z w : Y, DoubleTest (f a) (f b) (f z) (f w))

include hf h

theorem weighted_of_dense (a b : X) : WeightedTest a b := by
  intro z w t ht
  refine hf.induction_on₂ (p := fun u v =>
    4*t*dist z w^2 ≤ (1+t)*(penalty u v z + t*penalty u v w)) ?_ ?_ a b
  · unfold penalty
    exact isClosed_le (by fun_prop) (by fun_prop)
  intro x y
  refine hf.induction_on₂ (p := fun u v =>
    4*t*dist u v^2 ≤ (1+t)*(penalty (f x) (f y) u + t*penalty (f x) (f y) v)) ?_ ?_ z w
  · unfold penalty
    exact isClosed_le (by fun_prop) (by fun_prop)
  exact fun u v => (h x y u v).weight ht

theorem hasMidpoints_of_doubleTest [CompleteSpace X] : HasMidpoints X := by
  intro a b
  exact (weighted_of_dense hf h a b).exists_midpoint
    (approximates_of_dense hf (fun x y => (h x y x y).approximates) a b)

end
end ZilberPink.Trace.Rectangle
