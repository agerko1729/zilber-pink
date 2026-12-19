import ZilberPink.ADHAlgebraicity
import ZilberPink.ADFFiniteness
import ZilberPink.CFConclusion

/-!
# Geometry of the chosen domain in period rank at most one
-/

namespace ZilberPink.Coordinates.Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) {x : X} {Γ : Subgroup (RationalChange r)}
    (hΓ : V.monodromyGroup x ≤ Γ) (hl : V.DomainLevel hs x Γ)

include hs hl

theorem domainGeometry_one (hp : V.data.p (whole X) ≤ 1) : V.DomainGeometry hΓ :=
  ⟨V.closedTransported_one hs hp, V.isClosed_hodgeSingular_preimage_one hs hΓ hl hp,
    V.singular_proper_of_period_le_one hs hΓ hl hp⟩

end ZilberPink.Coordinates.Variation
