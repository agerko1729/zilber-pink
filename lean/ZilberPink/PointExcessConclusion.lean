import ZilberPink.PointExcessDirections
import ZilberPink.PointExcessComplex
import ZilberPink.ArithmeticSamplesTest

/-!
# Complex, rational and arithmetic tests with growing rank excess

All statements here are equivalences. On complex bases the
height criterion needs only the whole base. On rational bases
the same unconditional reduction to a whole-base arithmetic
test applies to arithmetic competitors. For the full rational
point test we use arbitrary complex inputs of full period rank.
-/

namespace ZilberPink.Coordinates.PointExcess

open Set AffinePrincipal
noncomputable section
variable {f : ℕ → ℕ}

def ComplexWitness (f : ℕ → ℕ) : Prop :=
  ∀ (d : ℕ) (p : PrimeChart.Pol d) (hp : p ≠ 0), let B := obj p hp
    ∀ W : WeightedVariation B.M 0, HasMonodromyRanks W → 4 ≤ W.r → 0 < d → W.V.data.p (whole B.X) = d →
      ∃ H : ℝ, ∀ x ∈ drops False W.V (whole B.X) (threshold f B W.r), PointWitness.HasWitness W.V x H

theorem analyticZilberPink_iff_witness (hf : SmallOnRays f) : AnalyticZilberPink ↔ ComplexWitness f := by
  constructor
  · intro h _ _ _ B W _ _ _ _
    have hZ := zilberPink_iff_moving_generic_bound.mpr (analyticZilberPink_iff_moving.mp h)
    have ht : 0 < threshold f B W.r := by unfold threshold;omega
    obtain ⟨H,hH⟩ := separators_of_finite (arith:=False) ((zilberPink_iff_numerical_nondensity.mp hZ).finiteOptima B W.V) (whole B.X) ht
    exact ⟨H,fun x hx => PointWitness.of_separator W.V x (hH x hx)⟩
  intro h
  apply (analyticZilberPink_iff hf).mpr
  intro d p hp B W hm hr hd he hg
  obtain ⟨H,hH⟩ := h d p hp W hm hr hd he
  obtain ⟨D,hD,hn,hh⟩ := PointWitness.nonDense W.V W.V.detectorFormats H
  exact hn (Subset.antisymm (subset_univ _) (hg.trans (closure_minimal (fun x hx => hh x (hH x hx)) hD)))

theorem analyticZilberPink_iff_sqrt : AnalyticZilberPink ↔ ComplexWitness Nat.sqrt :=
  analyticZilberPink_iff_witness smallOnRays_sqrt

theorem arithmeticSamples_iff (hf : SmallOnRays f) : ArithmeticSamples.ArithmeticTest ↔ Test True f :=
  ArithmeticSamples.arithmeticTest_iff.trans (arithmeticTest_iff hf)

theorem rationalPointTest_iff_arithmetic_loss (hf : SmallOnRays f) :
    RationalPointTest ↔ CMSweep.MovingComparison (Directions True f) ∧ CMSweep.MovingComparison PointWitness.LossDirections := by
  rw [← arithmeticTest_iff_directions hf,← RationalSweep.arithmeticWitness_iff,RationalSweep.rationalPointTest_iff]

end
end ZilberPink.Coordinates.PointExcess
