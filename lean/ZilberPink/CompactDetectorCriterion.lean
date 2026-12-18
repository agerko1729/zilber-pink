import ZilberPink.DetectorFormats
import ZilberPink.ProjectiveClasses
import ZilberPink.CompactPeriodSingular

/-!
# An exact self-pairing criterion on a compact base

The bound applies to detectors for the maximal members of
each family. Algebraicity of the test preimage is unnecessary.
For the quotient conclusion this preimage has to be proper.
On a compact smooth base a regular attained period guarantees
properness of the singular preimage in arbitrary rank.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
  {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r)

theorem detectorComponents_of_compact (hs : M.Smooth) (hk : M.ClassicallyCompact) : V.DetectorComponents :=
  fun _ _ => (V.tensorVariation _ _).boundedComponents_of_compact rfl hs.2 hk

theorem conclusion_iff_boundedPairings_compact (hs : M.Smooth) (hk : M.ClassicallyCompact) (A : Set X) :
    LocusConclusion V.data A ↔ V.BoundedPairings (V.testMaxima A) :=
  V.conclusion_iff_boundedPairings hs (V.detectorComponents_of_compact hs hk) A

variable {z : X} {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ)

/-- The numerical and combined families can have different
maximal members. Both sets of maxima enter the bound. -/
def chosenMaxima (T : Set (FlagQuotient V.label Γ)) : Set (Subvariety X) :=
  maximalMembers (V.chosenImageNumerical hΓ) ∪ maximalMembers (V.chosenCombined hΓ T)

theorem chosenMaxima_eq (hs : M.Smooth) (T : Set (FlagQuotient V.label Γ)) :
    V.chosenMaxima hΓ T = V.testMaxima (V.chosenPeriodMap hΓ ⁻¹' T) := by
  simp only [chosenMaxima, chosenCombined, testMaxima, V.chosenImageNumerical_eq hΓ,
    V.imageNumerical_eq_smooth hs, V.pathSpecial_eq_smooth hs, image_subset_iff]
  rfl

/-- For an arbitrary quotient test, properness is necessary
because the conclusion requires the combined union to be proper. -/
theorem chosenConclusion_iff_boundedPairings (hs : M.Smooth) (hc : V.DetectorComponents)
    (T : Set (FlagQuotient V.label Γ)) :
    V.ChosenConclusion hΓ T ↔
      V.BoundedPairings (V.chosenMaxima hΓ T) ∧ V.chosenPeriodMap hΓ ⁻¹' T ≠ univ := by
  rw [V.chosenConclusion_iff hΓ hs, V.imageLocusConclusion_iff_smooth hs,
    V.conclusion_iff_boundedPairings hs hc, V.chosenMaxima_eq hΓ hs]

variable (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u)
  (hI : ∀ e ∈ Γ, e.integral)

include hQ hI in
/-- On a compact smooth base, the singular test needs no additional
hypothesis, even when the group has torsion. -/
theorem periodConclusion_iff_boundedPairings_compact (hs : M.Smooth) (hk : M.ClassicallyCompact) :
    V.ChosenConclusion hΓ (V.periodSingular hΓ) ↔
      V.BoundedPairings (V.chosenMaxima hΓ (V.periodSingular hΓ)) := by
  rw [V.chosenConclusion_iff_boundedPairings hΓ hs (V.detectorComponents_of_compact hs hk),
    and_iff_left (V.periodSingular_preimage_ne_univ_compact hΓ hQ hI hs hk)]

include hQ hI in
/-- At period rank at most one, only maximal numerical members
need detectors with bounded self-pairings. -/
theorem periodConclusion_iff_numericalPairings_compact (hs : M.Smooth) (hk : M.ClassicallyCompact)
    (hp : V.data.p (whole X) ≤ 1) :
    V.ChosenConclusion hΓ (V.periodSingular hΓ) ↔
      V.BoundedPairings (maximalMembers (V.chosenImageNumerical hΓ)) := by
  rw [V.periodConclusion_iff_numerical_compact_curve hΓ hQ hI hs hk hp,
    V.chosenImageNumerical_eq, V.imageNumerical_eq_smooth hs]
  have hu : maximalMembers V.data.numerical ⊆ V.data.special := fun _ h => h.1.1
  rw [← V.finite_iff_boundedPairings hs (V.detectorComponents_of_compact hs hk) hu]
  exact ⟨And.left, finiteLocus_of_finite_max hs.1 _⟩

end ZilberPink.Coordinates.Variation
