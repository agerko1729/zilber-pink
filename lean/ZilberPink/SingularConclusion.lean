import ZilberPink.ChosenModel
import ZilberPink.ProjectiveFiniteness
import ZilberPink.SaturatedConclusion

/-!
# Finiteness with the singular test of a specified image model

The singularity test uses all nearby points of the given model.
The factorization alone does not compare its analytic structure
to an arithmetic quotient of the period domain.
-/

namespace ZilberPink.Coordinates.Variation.ImageFactorization

open Set

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [IrreducibleSpace X] [IrreducibleSpace Y]
    {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel Y m}
    {V : Variation M r} {z : X} {Γ : Subgroup (RationalChange r)}
    {hΓ : V.monodromyGroup z ≤ Γ} (D : V.ImageFactorization hΓ N)

theorem singularConclusion_of_families (hs : M.Smooth) (hc : Continuous D.f)
    (ht : V.ClosedTransported)
    (hf : ∀ W ∈ V.comparisonLoci (D.f ⁻¹' N.coordinateSingular),
      Nonempty (ComparisonFamily V (W : Set X))) :
    V.ChosenConclusion hΓ (D.ι '' N.coordinateSingular) := by
  apply V.chosenConclusion_of_comparisonLoci hΓ hs ht _ D.singular_preimage_ne_univ
  · rwa [D.preimage]
  · rw [D.preimage]
    exact N.isClosed_coordinateSingular.preimage hc

theorem singularConclusion_projective_of_families (hs : M.Smooth) (hp : M.Projective)
    (hf : ∀ W ∈ V.comparisonLoci (D.f ⁻¹' N.coordinateSingular),
      Nonempty (ComparisonFamily V (W : Set X))) :
    V.ChosenConclusion hΓ (D.ι '' N.coordinateSingular) :=
  D.singularConclusion_of_families hs (D.continuous hp hs.2)
    (V.closedTransported_of_projective hs.2 hp) hf

/-- Continuity is for the Zariski topologies. -/
theorem singularConclusion_low_rank (hs : M.Smooth) (hc : Continuous D.f) (hr : r ≤ 3) :
    V.ChosenConclusion hΓ (D.ι '' N.coordinateSingular) := by
  refine V.chosenConclusion_low_rank hΓ hs hr ?_ D.singular_preimage_ne_univ
  rw [D.preimage]
  exact N.isClosed_coordinateSingular.preimage hc

theorem singularConclusion_projective_low_rank (hs : M.Smooth) (hp : M.Projective) (hr : r ≤ 3) :
    V.ChosenConclusion hΓ (D.ι '' N.coordinateSingular) :=
  D.singularConclusion_low_rank hs (D.continuous hp hs.2) hr

end ZilberPink.Coordinates.Variation.ImageFactorization