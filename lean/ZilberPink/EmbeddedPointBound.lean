import ZilberPink.EmbeddedWeightOne
import ZilberPink.AffinePointPolynomial

/-!
# A point test on closed period embeddings at a single canonical level
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open AffinePrincipal

/-- The weight is one, with arbitrary Hodge indices. The period
map itself must be a closed analytic immersion at the indicated
level. There are no requirements on monodromy or on fixed factors. -/
def EmbeddedPointBound : Prop :=
  ∀ (d : ℕ) (p : PrimeChart.Pol d) (hp : p ≠ 0),
    let B := obj p hp
    ∀ (W : WeightedVariation B.M 1) (z : B.X),
      let Γ := W.V.monodromyGroup z ⊔ W.V.integralDomainGroup B.smooth z
      ∀ F : W.V.AlgebraicPeriodFactor B.smooth (Γ := Γ) (z := z) le_sup_left B.M,
        F.f = id → W.V.OpenPointBound

theorem EmbeddedWeightOneNonDensity.points (h : EmbeddedWeightOneNonDensity) : EmbeddedPointBound := by
  intro d p hp B W z Γ F he
  have hl : W.V.ArithmeticLevel B.smooth z Γ :=
    ⟨W.V.preservesDomain_sup_integralDomainGroup B.smooth z,W.V.integralDomainGroup_commensurable_sup B.smooth z⟩
  have hn := h.variation B W.V W.weight le_sup_left hl F he
  exact (W.V.openOrbitBound_of_numerical_nondense B.smooth hn).points
end
end ZilberPink.Coordinates
