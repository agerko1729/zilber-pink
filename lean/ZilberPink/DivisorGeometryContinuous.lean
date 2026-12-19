import ZilberPink.DivisorGeometryCopies
import ZilberPink.DivisorGeometryClosure
import ZilberPink.PeriodFactorPullback

/-!
# Algebraicity from continuous period extension
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set DomainQuotient Module
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r k d : ℕ}
    {M : ProjectiveModel X n} {U : Set X} [IrreducibleSpace U] {ho : IsOpen U}
    (V : Variation (M.restrictOpen ho) r) (hs : (M.restrictOpen ho).Smooth)
    {z : U} {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ)


namespace ContinuousPeriodExtension

variable {V hs hΓ} (E : V.ContinuousPeriodExtension hs hΓ)
    (hl : V.DomainLevel hs z Γ) (ht : M.Smooth)
    {b : DomainQuotient Γ (V.hodgeDomain z)} (L : EmbeddingChart b k)

variable (hk : M.ClassicallyCompact)
    (hQ : ∀ e ∈ Γ, ∀ u t, pairing (V.Q z) (e.l.mulVec u) (e.l.mulVec t) = pairing (V.Q z) u t)
    (hI : ∀ e ∈ Γ, e.integral)

include E hl ht hk hQ hI in
theorem closedTensorOrbits : V.ClosedTensorOrbits := by
  intro i x _ m j v hv _ _
  rw [← V.preimage_copyLocus hs hΓ hQ hI i v]
  exact E.isClosed_preimage hl ht hk (V.analytic_copyLocus hs hΓ hl hQ hI i v hv)

include E hl ht hk hQ hI in
theorem geometry : V.ClosedTensorOrbits ∧ V.AnalyticPeriodClosure hΓ ∧ V.DomainGeometry hΓ := by
  have h := E.closedTensorOrbits hl ht hk hQ hI
  exact ⟨h,E.analyticPeriodClosure hl ht hk,V.closedTransported_of_tensorOrbits h,E.singular_preimage hl ht hk⟩

end ContinuousPeriodExtension
end ZilberPink.Coordinates.Variation
