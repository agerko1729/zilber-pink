import ZilberPink.ConnectedLevelData
import ZilberPink.HodgeQuotient
import ZilberPink.SPModelObj
import ZilberPink.StalkVariationCharts
import ZilberPink.SubperiodGeneric

/-!
# The pure integral atypical Hodge locus for a proper period map
-/

namespace ZilberPink.Coordinates.BKU

open Function Set Filter
open scoped Topology
noncomputable section

open DomainQuotient

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {r n : ℕ} {M : ProjectiveModel X n} (V : Variation M r) {z : X}
    {Γ : Subgroup (RationalChange r)} (hg : V.monodromyGroup z ≤ Γ)

/-- Dimensions of the generic domain and the actual period image of Y. -/
def Dimensions (Y : Subvariety X) (a p : ℕ) : Prop :=
  (∃ x, V.GenericByPaths Y x ∧ V.RegularOrbit x a) ∧
  let S := V.domainPeriodImage hg (V.hodgeDomain z) Y
  ∃ t ∈ S, Regular S t p

/-- Definition 2.2 of Baldi, Klingler and Ullmo. The codimensions in the
inequality use the same ambient dimension a. The singularity test on
the entire image of Y uses the period image of the whole base. -/
def atypical : Set (Subvariety X) :=
  {Y | Y ∈ V.pathSpecial ∧
    ((∃ a p b q, Dimensions V hg (whole X) a p ∧ Dimensions V hg Y b q ∧
      (a : ℤ) - q < ((a : ℤ) - p) + ((a : ℤ) - b)) ∨
      ∀ t ∈ V.domainPeriodImage hg (V.hodgeDomain z) Y,
        ¬ ∃ k, Regular (V.domainPeriodImage hg (V.hodgeDomain z) (whole X)) t k)}

/-- The target in this file is the single-pure-weight version of
Conjecture 2.5 with a proper map and a connected neat integral level.
The proposition quantifies over arbitrary ranks and permits q = 0.
It is open in this project. -/
def Conjecture : Prop :=
  ∀ (B : ModelObj) (r : ℕ) (D : StalkVariation B.M r) (z : B.X) (Γ : Subgroup (RationalChange r))
    (hg : D.atlas.monodromyGroup z ≤ Γ), Γ ≤ D.atlas.integralIdentityGroup B.smooth z →
    Γ.relIndex (D.atlas.integralGenericGroup B.smooth z) ≠ 0 → NeatLevel Γ →
    IsProperMap (D.atlas.hodgePeriodMap hg B.smooth) →
    (maximalMembers (atypical D.atlas hg)).Finite

end
end ZilberPink.Coordinates.BKU
