import ZilberPink.MotionPairs

/-!
# Compatibility of secants at a variable scale
-/

namespace ZilberPink.Energy.Motion

open Function Set Filter
open scoped Topology
noncomputable section

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] (p : ι ↪ ℂ)

def secant (u : ι → ℂ) (a : Pair ι) := (u a.1.1 - u a.1.2) / (p a.1.1 - p a.1.2)

/-- The cost of comparing secants through an intermediate point.
The right side is small at a point near two pairs of comparable lengths. -/
def Consistent (s : Pair ι → ℂ) : Prop :=
  ∀ (x : ℂ), x ∉ range p → ∀ a b, ‖s a - s b‖ ≤ 1 + Real.log (penalty p a x) + Real.log (penalty p b x)

end
end ZilberPink.Energy.Motion
