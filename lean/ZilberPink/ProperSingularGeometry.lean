import ZilberPink.ExactDomain
import ZilberPink.LocalInertiaMaximal
import ZilberPink.ABPGeometry

/-!
# The singular preimage problem for proper period maps at all levels
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

/-- Compactness of the base is not required. The closure of the whole
    image, at the specified level, is the one used by hodgeSingular. -/
def ProperSingularGeometry : Prop :=
  ∀ (B : ModelObj) (r : ℕ) (V : Variation B.M r), B.M.HasExactCrossingCover →
    ∀ (z : B.X) (Γ : Subgroup (RationalChange r)) (hΓ : V.monodromyGroup z ≤ Γ),
      V.DomainLevel B.smooth z Γ → IsProperMap (V.hodgePeriodMap hΓ B.smooth) →
        IsClosed (V.chosenPeriodMap hΓ ⁻¹' V.hodgeSingular hΓ)

theorem ProperSingularGeometry.applies [IrreducibleSpace X] (hp : ProperSingularGeometry)
    (V : Variation M r) (hs : M.Smooth) (hc : M.HasExactCrossingCover) {z : X}
    (hΓ : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel hs z Γ)
    (hpr : IsProperMap (V.hodgePeriodMap hΓ hs)) : V.DomainGeometry hΓ :=
  (V.domainGeometry_iff_exact hs hΓ hl hc).mpr (hp ⟨X,n,M,hs⟩ r V hc z Γ hΓ hl hpr)

end
end ZilberPink.Coordinates
