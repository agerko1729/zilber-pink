import ZilberPink.ConnectedEmbeddedZilberPink
import ZilberPink.JointGrowthLists

/-!
# Algebraic period images at arithmetic levels inside the generic group
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

/-- Require a model only at the arithmetic subgroups of the generic
group that preserve the domain and contain the given monodromy. -/
def GenericPeriodModels : Prop :=
  ∀ (B : ModelObj) (r : ℕ) (D : StalkVariation B.M r) (z : B.X) (Γ : Subgroup (RationalChange r))
    (hg : D.atlas.monodromyGroup z ≤ Γ), D.atlas.ArithmeticLevel B.smooth z Γ →
    (∀ e ∈ Γ, e.l ∈ D.atlas.genericGroup z) →
    ∃ (T : Type) (_ : TopologicalSpace T) (_ : IrreducibleSpace T) (m : ℕ)
      (N : ProjectiveModel T m) (F : D.atlas.AlgebraicPeriodFactor B.smooth hg N), DenseRange F.f

/-- Universal finiteness at these levels with a supplied dominant
algebraic period model. -/
def GenericFactoredZilberPink : Prop :=
  ∀ (B : ModelObj) (r : ℕ) (D : StalkVariation B.M r) (z : B.X) (Γ : Subgroup (RationalChange r))
    (hg : D.atlas.monodromyGroup z ≤ Γ), D.atlas.ArithmeticLevel B.smooth z Γ →
    (∀ e ∈ Γ, e.l ∈ D.atlas.genericGroup z) →
    ∀ (T : Type) [TopologicalSpace T] [IrreducibleSpace T] (m : ℕ) (N : ProjectiveModel T m)
      (F : D.atlas.AlgebraicPeriodFactor B.smooth hg N), DenseRange F.f →
        FiniteUnion (D.atlas.algebraicAtypical F.regular)

def GenericAlgebraicZilberPink : Prop := GenericPeriodModels ∧ GenericFactoredZilberPink

theorem AlgebraicPeriodModels.generic (h : AlgebraicPeriodModels) : GenericPeriodModels :=
  fun B r D z Γ hg hl _ => h B r D z Γ hg hl

theorem GenericFactoredZilberPink.connected (h : GenericFactoredZilberPink) : ConnectedFactoredZilberPink := by
  intro B r D z Γ hg hi hf _
  exact h B r D z Γ hg (D.atlas.arithmeticLevel_of_connected B.smooth z hi hf)
    (fun _ he => (D.atlas.integralIdentityGroup_le_domain B.smooth z (hi he)).1.2)

theorem analyticZilberPink_iff_genericFactored : AnalyticZilberPink ↔ GenericFactoredZilberPink := by
  constructor
  · exact fun h B r D z Γ hg hl _ => h.factored B r D z Γ hg hl
  exact fun h => analyticZilberPink_iff_connectedFactored.mpr h.connected

theorem genericAlgebraicZilberPink_iff_growth :
    GenericAlgebraicZilberPink ↔ GenericPeriodModels ∧ JointGrowth.ComplexLists (fun _ => 0) := by
  rw [GenericAlgebraicZilberPink,←analyticZilberPink_iff_genericFactored,JointGrowth.analyticZilberPink_iff_linear]

theorem algebraicZilberPink_iff_genericAlgebraic :
    AlgebraicZilberPink ↔ AlgebraicPeriodModels ∧ GenericAlgebraicZilberPink := by
  rw [algebraicZilberPink_iff_analytic,GenericAlgebraicZilberPink,←analyticZilberPink_iff_genericFactored]
  exact ⟨fun h => ⟨h.1,h.1.generic,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
end
end ZilberPink.Coordinates
