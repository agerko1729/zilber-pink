import ZilberPink.BoundedBasisHeights
import ZilberPink.CompactDetectorCriterion

/-!
# Exact finiteness tests using marked Hodge basis heights

A single bound suffices for the maximal members of the two
families. The height is measured in a fixed reference lattice;
the integral isometry can be chosen separately for each member.
Existence of a simultaneous bound remains open in general.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
  {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r)

theorem boundedPairings_iff_boundedBasisHeights (hs : M.Smooth) (hc : V.DetectorComponents)
    (z : X) {U : Set (Subvariety X)} (hu : U ⊆ V.data.special) :
    V.BoundedPairings U ↔ V.BoundedBasisHeights z U :=
  (V.finite_iff_boundedPairings hs hc hu).symm.trans
    (V.finite_iff_boundedBasisHeights hs (V.closedTransported_of_detectorComponents hc) z hu)

theorem conclusion_iff_boundedBasisHeights (hs : M.Smooth) (ht : V.ClosedTransported) (z : X) (A : Set X) :
    LocusConclusion V.data A ↔ V.BoundedBasisHeights z (V.testMaxima A) := by
  have hu : V.testMaxima A ⊆ V.data.special := by
    rintro Z (h | h)
    · exact h.1.1
    · exact h.1.elim And.left And.left
  rw [← V.finite_iff_boundedBasisHeights hs ht z hu]
  refine ⟨fun h => h.1.1.union h.2.1, fun h => ?_⟩
  exact ⟨finiteLocus_of_finite_max hs.1 _ (h.subset subset_union_left),
    finiteLocus_of_finite_max hs.1 _ (h.subset subset_union_right)⟩

variable {z : X} {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ)

theorem chosenConclusion_iff_boundedBasisHeights (hs : M.Smooth) (ht : V.ClosedTransported)
    (T : Set (FlagQuotient V.label Γ)) :
    V.ChosenConclusion hΓ T ↔
      V.BoundedBasisHeights z (V.chosenMaxima hΓ T) ∧ V.chosenPeriodMap hΓ ⁻¹' T ≠ univ := by
  rw [V.chosenConclusion_iff hΓ hs, V.imageLocusConclusion_iff_smooth hs,
    V.conclusion_iff_boundedBasisHeights hs ht z, V.chosenMaxima_eq hΓ hs]

variable (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u)
  (hI : ∀ e ∈ Γ, e.integral)

include hQ hI in
theorem periodConclusion_iff_boundedBasisHeights_compact (hs : M.Smooth) (hk : M.ClassicallyCompact) :
    V.ChosenConclusion hΓ (V.periodSingular hΓ) ↔
      V.BoundedBasisHeights z (V.chosenMaxima hΓ (V.periodSingular hΓ)) := by
  rw [V.chosenConclusion_iff_boundedBasisHeights hΓ hs (V.closedTransported_of_projective hs.2 hk.projective),
    and_iff_left (V.periodSingular_preimage_ne_univ_compact hΓ hQ hI hs hk)]

include hQ hI in
theorem periodConclusion_iff_numericalBasisHeights_compact (hs : M.Smooth) (hk : M.ClassicallyCompact)
    (hp : V.data.p (whole X) ≤ 1) :
    V.ChosenConclusion hΓ (V.periodSingular hΓ) ↔
      V.BoundedBasisHeights z (maximalMembers (V.chosenImageNumerical hΓ)) := by
  rw [V.periodConclusion_iff_numericalPairings_compact hΓ hQ hI hs hk hp,
    V.chosenImageNumerical_eq, V.imageNumerical_eq_smooth hs]
  exact V.boundedPairings_iff_boundedBasisHeights hs (V.detectorComponents_of_compact hs hk) z fun _ h => h.1.1

end ZilberPink.Coordinates.Variation
