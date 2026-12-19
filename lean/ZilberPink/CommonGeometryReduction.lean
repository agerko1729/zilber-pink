import ZilberPink.CuspLatticeFull
import ZilberPink.MeasuredPowerCriterion

/-!
# The remaining geometric tests after the common-face boundary theorem
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section


namespace Variation
variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
  (V : Variation M r) (hs : M.Smooth) {z : X} {Γ : Subgroup (RationalChange r)}
  (hΓ : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel hs z Γ)

def ResidualBoundaryGeometry : Prop :=
  (¬ V.CommonBoundaryCover → V.DomainGeometry hΓ) ∧
  (V.CommonBoundaryCover → V.data.p (whole X) ≠ V.data.a (whole X) →
    IsClosed (V.chosenPeriodMap hΓ ⁻¹' V.hodgeSingular hΓ))

include hs hl in
theorem domainGeometry_iff_residualBoundary : V.DomainGeometry hΓ ↔ V.ResidualBoundaryGeometry hΓ := by
  constructor
  · exact fun h => ⟨fun _ => h,fun hc _ => (V.domainGeometry_iff_commonBoundary_cover hs hΓ hl hc).mp h⟩
  rintro ⟨h₁,h₂⟩
  by_cases hc : V.CommonBoundaryCover
  · by_cases h : V.data.p (whole X) = V.data.a (whole X)
    · exact V.domainGeometry_commonBoundary_full hs hΓ hl hc h
    exact (V.domainGeometry_iff_commonBoundary_cover hs hΓ hl hc).mpr (h₂ hc h)
  exact h₁ hc

end Variation

end
end ZilberPink.Coordinates
