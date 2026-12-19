import ZilberPink.BBTFunctions
import ZilberPink.AnalyticChangeIso
import ZilberPink.BBTDimension

/-!
# Locally ringed spaces of reduced algebraic and analytic period closures
-/

namespace ZilberPink.Coordinates.Variation

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

variable [IrreducibleSpace X] {V : Variation M r} {x z : X}

open DomainQuotient ComplexGerms
namespace AlgebraicPeriodFactor

variable {hs : M.Smooth} {hΓ : V.monodromyGroup z ≤ Γ}
  (F : V.AlgebraicPeriodFactor hs hΓ N)

open CategoryTheory
variable (hl : V.DomainLevel hs z Γ) (Y : Subvariety X)

/-- The source uses analytic functions locally extending to the
ambient projective coordinate charts. Both spaces are reduced. -/
def spaceIso : (N.partFunctions (F.regular.imageClosure Y : Set T)).space ≅ V.periodSpace hs hΓ hl Y :=
  (F.preserves hl Y).iso

theorem spaceIso_apply (t : N.complexPart (F.regular.imageClosure Y : Set T)) :
    (show V.periodClosure hΓ Y from (F.spaceIso hl Y).hom.base t).val = F.embed t.val := rfl

end AlgebraicPeriodFactor
end
end ZilberPink.Coordinates.Variation
