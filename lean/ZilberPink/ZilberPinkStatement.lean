import ZilberPink.AlgebraicZilberPink

/-!
# Integral Zilber–Pink, with existence of the period model at the given level
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

/-- There is a dominant algebraic period model at this level. The maximal
atypical special subvarieties are finite in number and cover the locus,
which is proper and Zariski closed. The target may be singular. -/
def LocusAtLevel (B : ModelObj) {r : ℕ} (D : StalkVariation B.M r)
    (z : B.X) (Γ : Subgroup (RationalChange r)) (hg : D.atlas.monodromyGroup z ≤ Γ) : Prop :=
  ∃ (T : Type) (_ : TopologicalSpace T) (_ : IrreducibleSpace T) (m : ℕ)
    (N : ProjectiveModel T m) (F : D.atlas.AlgebraicPeriodFactor B.smooth hg N),
    DenseRange F.f ∧
    let U := D.atlas.algebraicAtypical F.regular
    (maximalMembers U).Finite ∧ locus U = locus (maximalMembers U) ∧
      IsClosed (locus U) ∧ locus U ≠ Set.univ

/-- Universal target. A single pure weight is part of the variation. The level
preserves the domain, contains monodromy and lies in the generic group.
There is no lower bound on the period dimension of any special member.

This definition is a proposition. Its unconditional proof is open here. -/
def IntegralHodgeLocusConjecture : Prop :=
  ∀ (B : ModelObj) (r : ℕ) (D : StalkVariation B.M r) (z : B.X) (Γ : Subgroup (RationalChange r))
    (hg : D.atlas.monodromyGroup z ≤ Γ), D.atlas.ArithmeticLevel B.smooth z Γ →
      (∀ e ∈ Γ, e.l ∈ D.atlas.genericGroup z) → LocusAtLevel B D z Γ hg

end
end ZilberPink.Coordinates
