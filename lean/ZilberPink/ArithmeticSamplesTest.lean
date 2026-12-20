import ZilberPink.ArithmeticSamplesMoving

/-!
# A weight-zero arithmetic test with arithmetic samples
-/

namespace ZilberPink.Coordinates.ArithmeticSamples

open Set CMSweep AffinePrincipal AffinePrincipal.Incidence
noncomputable section

def ArithmeticTest : Prop :=
  ∀ (d : ℕ) (q : RatPol d) (hq : q ≠ 0), Tests (openObj q hq)

private theorem on_principal (h : ArithmeticTest) {d : ℕ} (p : PrimeChart.Pol d)
    (hp : p ≠ 0) (q : RationalPolynomial d) (hq : rationalMap d q = p) : Tests (obj p hp) := by
  subst p
  exact h d q (fun h' => hp (by rw [h',map_zero]))

theorem arithmeticTest_iff : ArithmeticTest ↔ RationalSweep.ArithmeticTest := by
  constructor
  · rintro h E ⟨q,hq⟩
    exact (on_principal h E.p E.hp q hq).bounds E.V E.period
  intro h _ q hq W _ _ L _
  have ht := h.drops (stable_open q hq) (W.withFrozen L).V (whole (openObj q hq).X) (openObj q hq).M.definedOverAlgebraics_univ
  exact (RationalSweep.zero_iff _ _).mp ((RationalSweep.bound_iff _ _).mpr ht 0)

def Heights : Prop :=
  ∀ (d : ℕ) (q : RatPol d) (hq : q ≠ 0), let B := openObj q hq
    ∀ (W : WeightedVariation B.M 0) (z : B.X), Moving W z → ∀ L : List B.X,
      (∀ x ∈ L, Chow.DefinedOverAlgebraics B.M.chow {x}) →
      let V := (W.withFrozen L).V
      ∃ H : ℝ, ∀ x ∈ PointWitness.arithmeticPoints V (whole B.X), PointWitness.HasWitness V x H

theorem heights_iff : Heights ↔ ArithmeticTest := by
  constructor
  · intro h d q hq W z hm L hL
    let V := (W.withFrozen L).V
    obtain ⟨H,hH⟩ := h d q hq W z hm L hL
    obtain ⟨D,hD,hn,hd⟩ := PointWitness.nonDense V V.detectorFormats H
    exact ⟨D,hD,fun hv => hn (Subset.antisymm (subset_univ _) hv),fun x hx ha ht => hd x (hH x ⟨hx,ha,ht⟩)⟩
  intro h _ q hq B W _ _ L _ V
  have hd := (arithmeticTest_iff.mp h).competitors (stable_open q hq) V
  obtain ⟨H,hH⟩ := PointSeparator.arithmeticHeight_of_competitors V hd (whole B.X)
  exact ⟨H,fun x hx => PointWitness.of_separator V x (hH x hx.1 hx.2.1 hx.2.2)⟩

theorem rationalPointTest_iff : RationalPointTest ↔ Heights ∧ MovingComparison PointWitness.LossDirections := by
  rw [heights_iff,arithmeticTest_iff,← RationalSweep.arithmeticWitness_iff,RationalSweep.rationalPointTest_iff]

end
end ZilberPink.Coordinates.ArithmeticSamples
