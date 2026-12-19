import ZilberPink.ExactBoundaryClasses
import ZilberPink.CuspLatticeFull

/-!
# Finite atypical union at full orbit rank on a base with a crossing presentation
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r) (hs : M.Smooth)
    {z : X} {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ)
    (hl : V.DomainLevel hs z Γ) (hc : M.HasExactCrossingCover)

include hs hl hc

theorem domainGeometry_iff_exact : V.DomainGeometry hΓ ↔
    IsClosed (V.chosenPeriodMap hΓ ⁻¹' V.hodgeSingular hΓ) := by
  rw [DomainGeometry,and_iff_left (V.singular_proper_of_crossing_cover hs hΓ hl hc.crossing),
    and_iff_right (V.closedTransported_of_exact hs hc)]

theorem domainConclusion_exact_full (hp : V.data.p (whole X) = V.data.a (whole X)) :
    V.chosenImageNumerical hΓ = ∅ ∧
      locus (V.chosenCombined hΓ (V.hodgeSingular hΓ)) = V.chosenPeriodMap hΓ ⁻¹' V.hodgeSingular hΓ ∧
      V.ChosenConclusion hΓ (V.hodgeSingular hΓ) := by
  have hd := V.full_domainPeriodImage_closure_of_analytic hs hΓ hl
    (V.analyticPeriodClosure_of_crossing_cover hs hΓ hl hc.crossing).1 hp
  apply V.fullConclusion_of_special_singular hs hΓ hl hd hp
  obtain ⟨P⟩ := V.exists_integralPresentation hs hΓ hl
  let W := P.lattice.variation hs
  let hΓ' := P.lattice.monodromyGroup_le hs hΓ
  rw [P.preimage_eq hΓ, ← P.lattice.data_eq hs]
  exact W.special_singular_of_dense hs hΓ' (P.domainLevel hl) (P.dense_image hΓ hd)
    P.isometry P.integral (W.isClosed_periodStabilizerCount_of_components hΓ' P.isometry P.integral hs
      ((W.tensorVariation 2 1).boundedComponents_of_exact hs hc rfl))

theorem domainGeometry_exact_full (hp : V.data.p (whole X) = V.data.a (whole X)) :
    V.DomainGeometry hΓ := by
  apply (V.domainGeometry_iff_exact hs hΓ hl hc).mpr
  obtain ⟨_,he,h⟩ := V.domainConclusion_exact_full hs hΓ hl hc hp
  rw [← he]
  exact h.2.1.2.2

end ZilberPink.Coordinates.Variation
