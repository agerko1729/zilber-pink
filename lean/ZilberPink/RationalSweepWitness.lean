import ZilberPink.RationalSweepWhole
import ZilberPink.PointWitnessLie

/-!
# One bounded Hodge class at arithmetic points on whole embedded bases
-/

namespace ZilberPink.Coordinates.RationalSweep

open Set CMSweep PointWitness
noncomputable section

/-- The formats are fixed by the system. One vector suffices at each
strict arithmetic point drop, if it ceases to be Hodge arbitrarily
near the point. -/
def ArithmeticWitness : Prop :=
  ∀ E : EmbeddedSystem, E.RationalBase → ∃ H : ℝ,
    ∀ x ∈ arithmeticPoints E.V (whole E.B.X), HasWitness E.V x H

theorem arithmeticWitness_iff : ArithmeticWitness ↔ ArithmeticTest := by
  constructor
  · intro h E he
    obtain ⟨H,hH⟩ := h E he
    obtain ⟨D,hD,hn,hd⟩ := nonDense E.V E.V.detectorFormats H
    exact ⟨D,hD,fun hv => hn (Subset.antisymm (subset_univ _) hv),fun x hx ha ht => hd x (hH x ⟨hx,ha,ht⟩)⟩
  intro h E he
  obtain ⟨H,hH⟩ := PointSeparator.arithmeticHeight_of_competitors E.V (h.competitors he.stable E.V) (whole E.B.X)
  exact ⟨H,fun x hx => of_separator E.V x (hH x hx.1 hx.2.1 hx.2.2)⟩

theorem rationalPointTest_iff : RationalPointTest ↔ ArithmeticWitness ∧ MovingComparison LossDirections := by
  rw [arithmeticWitness_iff,arithmeticTest_iff,← arithmeticDirections_iff,rationalPointTest_iff_directions]

end
end ZilberPink.Coordinates.RationalSweep
