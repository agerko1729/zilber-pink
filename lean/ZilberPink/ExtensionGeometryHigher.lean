import ZilberPink.ExtensionGeometryConclusion
import ZilberPink.AtypicalLocusHigher

/-!
# Remaining higher-dimensional boundary geometry

The uniform geometry input need only cover variations for
which no regular surjection yields a compact extension.
-/

namespace ZilberPink.Coordinates

def HigherGeometryWithoutExtension : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [IrreducibleSpace X] (n : ℕ)
    (M : ProjectiveModel X n) (hs : M.Smooth) (r : ℕ) (V : Variation M r),
    4 ≤ r → 2 ≤ V.data.p (whole X) → 2 ≤ V.data.a (whole X) → ¬ V.HasExtendingPullback →
      ∀ (z : X) (Γ : Subgroup (RationalChange r)) (hΓ : V.monodromyGroup z ≤ Γ),
        V.ArithmeticLevel hs z Γ →
        (∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u) →
        (∀ e ∈ Γ, e.integral) → V.DomainGeometry hΓ

theorem higherPeriodGeometry_iff_without_extension : HigherPeriodGeometry ↔ HigherGeometryWithoutExtension := by
  constructor
  · intro hg X _ _ n M hs r V hr hp ha he
    exact hg X n M hs r V hr hp ha (fun hc => he ((V.hasCompactExtension_compact hs hc).hasExtendingPullback hs))
  intro hg X _ _ n M hs r V hr hp ha _ z Γ hΓ hl hQ hI
  by_cases he : V.HasExtendingPullback
  · exact (he.geometry hs hΓ hl.domain).2.2
  exact hg X n M hs r V hr hp ha he z Γ hΓ hl hQ hI

end ZilberPink.Coordinates
