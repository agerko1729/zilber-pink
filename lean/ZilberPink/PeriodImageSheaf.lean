import ZilberPink.RationalEmbedding
import ZilberPink.DomainCoordinates
import ZilberPink.PeriodRegularSections
import ZilberPink.AnalyticLocalRing
import ZilberPink.AnalyticOpenChart
import ZilberPink.AtypicalByDimension

/-!
# The reduced analytic function sheaf of a period image closure
-/

namespace ZilberPink.Coordinates.Variation

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

variable [IrreducibleSpace X] {V : Variation M r} {x z : X}

open DomainQuotient TopologicalSpace

variable (V : Variation M r) (hs : M.Smooth) (hΓ : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel hs z Γ)

abbrev periodClosure (Y : Subvariety X) : Set (DomainQuotient Γ (V.hodgeDomain z)) :=
  closure (V.domainPeriodImage hΓ (V.hodgeDomain z) Y)

def periodFunctions (Y : Subvariety X) : AnalyticFunctions (TopCat.of (V.periodClosure hΓ Y)) :=
  functions _ fun y => V.exists_domainEmbeddingChart hs hΓ hl y.1

def periodSpace (Y : Subvariety X) : AlgebraicGeometry.LocallyRingedSpace :=
  (V.periodFunctions hs hΓ hl Y).space

theorem periodSpace_reduced (Y : Subvariety X) (y : V.periodSpace hs hΓ hl Y) :
    IsReduced ((V.periodSpace hs hΓ hl Y).presheaf.stalk y) :=
  (V.periodFunctions hs hΓ hl Y).reduced y

theorem holomorphic_iff_sections (Y : Subvariety X) (y : V.periodClosure hΓ Y)
    (u : DomainQuotient Γ (V.hodgeDomain z) → ℂ) :
    Holomorphic (V.periodClosure hΓ Y) y.1 u ↔
      ∃ U : Opens (V.periodClosure hΓ Y), y ∈ U ∧
        (fun w : U => u w.val.val) ∈ (V.periodFunctions hs hΓ hl Y).sections U :=
  (relative_iff (V.isOpenQuotientMap_domain hs hΓ hl).continuous u).symm.trans
    ((V.periodFunctions hs hΓ hl Y).test_iff_sections (u ∘ Subtype.val))

theorem regular_iff_periodCoordinates (Y : Subvariety X) (y : V.periodClosure hΓ Y) (k : ℕ) :
    Regular (V.periodClosure hΓ Y) y.1 k ↔ (V.periodFunctions hs hΓ hl Y).HasCoordinates y k :=
  (regular_iff_sections (fun b => V.exists_domainEmbeddingChart hs hΓ hl b.1)).trans
    ((V.periodFunctions hs hΓ hl Y).regular_iff_coordinates y k)
end
end ZilberPink.Coordinates.Variation
