import ZilberPink.RestrictedLevelConnected
import ZilberPink.EmbeddedZilberPink

/-!
# The simultaneous weight, level and period-embedding test
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

/-- Weight one is a condition on the weight. Negative Hodge indices
are allowed. The level and the identity factor refer to the same
period map. A point violates the bound if the generic orbit dimension
drops by strictly more than the source dimension. -/
def ConnectedEmbeddedPoints : Prop :=
  ∀ (B : ModelObj) (W : WeightedVariation B.M 1) (z : B.X)
    (hg : W.V.monodromyGroup z ≤ W.V.connectedPrincipalGroup B.smooth z 4)
    (F : W.V.AlgebraicPeriodFactor B.smooth hg B.M), F.f = id → W.V.OpenPointBound

/-- The algebraic-image version at neat finite-index levels in the
real identity component of the generic group. -/
def ConnectedFactoredZilberPink : Prop :=
  ∀ (B : ModelObj) (r : ℕ) (D : StalkVariation B.M r) (z : B.X) (Γ : Subgroup (RationalChange r))
    (hg : D.atlas.monodromyGroup z ≤ Γ), Γ ≤ D.atlas.integralIdentityGroup B.smooth z →
    Γ.relIndex (D.atlas.integralGenericGroup B.smooth z) ≠ 0 → NeatLevel Γ →
    ∀ (T : Type) [TopologicalSpace T] [IrreducibleSpace T] (m : ℕ) (N : ProjectiveModel T m)
      (F : D.atlas.AlgebraicPeriodFactor B.smooth hg N), DenseRange F.f →
        FiniteUnion (D.atlas.algebraicAtypical F.regular)

theorem FactoredZilberPink.connectedFactored (h : FactoredZilberPink) : ConnectedFactoredZilberPink :=
  fun B r D z Γ hg hi hf _ => h B r D z Γ hg (D.atlas.arithmeticLevel_of_connected B.smooth z hi hf)
end
end ZilberPink.Coordinates
