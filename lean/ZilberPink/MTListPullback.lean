import ZilberPink.MTListSum
import ZilberPink.MTPullback

/-!
# Retaining a pulled back list of variations

Block sum commutes with regular pullback in the specified
markings. Erasing other summands gives a local Hodge quotient
onto the pullback of the joint variation on the target.
-/

namespace ZilberPink.Coordinates.WeightedVariation

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T] {n m : ℕ}
    {M : ProjectiveModel X n} {N : ProjectiveModel T m} {f : T → X}
    (hf : N.RegularInCharts M f) {w : ℤ}

/-- Keep the weight and the ordering of the columns under pullback. -/
def pullback (U : WeightedVariation M w) : WeightedVariation N w :=
  ⟨U.r, U.V.pullback hf, U.weight⟩

theorem pullback_plus (U W : WeightedVariation M w) :
    pullback hf (plus U W) = plus (pullback hf U) (pullback hf W) := rfl

theorem pullback_sum (K : List (WeightedVariation M w)) :
    pullback hf (sum K) = sum (K.map (pullback hf)) := by
  induction K with
  | nil => rfl
  | cons U K ih => rw [List.map_cons, sum, sum, pullback_plus, ih]

theorem quotient_of_pullback_sublist {K : List (WeightedVariation M w)}
    {L : List (WeightedVariation N w)} (h : (K.map (pullback hf)).Sublist L) :
    (sum L).V.LocalHodgeQuotient ((sum K).V.pullback hf) := by
  have H := quotient_of_sublist h
  rw [← pullback_sum hf K] at H
  exact H

end ZilberPink.Coordinates.WeightedVariation
