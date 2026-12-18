import ZilberPink.DomainCurves

/-!
# Integral Hodge bounds at the original rational level

The change of reference lattice is only needed to prove
properness of the singular preimage. These bounds use the
original polarization and lattice.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r) (hs : M.Smooth)
    {z : X} {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ)
    (hl : V.DomainLevel hs z Γ) (hk : M.ClassicallyCompact)
include hs hl hk

theorem domainConclusion_iff_boundedPairings :
    V.ChosenConclusion hΓ (V.hodgeSingular hΓ) ↔
      V.BoundedPairings (V.chosenMaxima hΓ (V.hodgeSingular hΓ)) := by
  rw [V.chosenConclusion_iff_boundedPairings hΓ hs (V.detectorComponents_of_compact hs hk),
    and_iff_left (V.domainSingular_preimage_ne_univ_compact hs hΓ hl hk)]

theorem domainConclusion_iff_numericalPairings (hp : V.data.p (whole X) ≤ 1) :
    V.ChosenConclusion hΓ (V.hodgeSingular hΓ) ↔
      V.BoundedPairings (maximalMembers (V.chosenImageNumerical hΓ)) := by
  rw [V.domainConclusion_iff_numerical_compact_curve hs hΓ hl hk hp,
    V.chosenImageNumerical_eq, V.imageNumerical_eq_smooth hs]
  have hu : maximalMembers V.data.numerical ⊆ V.data.special := fun _ h => h.1.1
  rw [← V.finite_iff_boundedPairings hs (V.detectorComponents_of_compact hs hk) hu]
  exact ⟨And.left, finiteLocus_of_finite_max hs.1 _⟩

theorem domainConclusion_iff_numericalBasisHeights (hp : V.data.p (whole X) ≤ 1) :
    V.ChosenConclusion hΓ (V.hodgeSingular hΓ) ↔
      V.BoundedBasisHeights z (maximalMembers (V.chosenImageNumerical hΓ)) := by
  rw [V.domainConclusion_iff_numericalPairings hs hΓ hl hk hp,
    V.chosenImageNumerical_eq, V.imageNumerical_eq_smooth hs]
  exact V.boundedPairings_iff_boundedBasisHeights hs (V.detectorComponents_of_compact hs hk) z fun _ h => h.1.1

end ZilberPink.Coordinates.Variation
