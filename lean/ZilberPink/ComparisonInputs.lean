import ZilberPink.ComparisonFamilies
import ZilberPink.DomainGeometry
import ZilberPink.LowDomainOptima
import ZilberPink.SmoothImage

/-!
# Reduction to bounded classes and arithmetic families

The two local dimension comparisons follow from Zariski
closedness of the transported group containment loci. The
bounded class and family hypotheses remain open in general.
-/

namespace ZilberPink.Coordinates

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r)

namespace Variation

/-- The two optimality inputs refer to the whole base and the
specified test set. This version works for arbitrary test sets. -/
theorem imageConclusion_of_finite_optima (hs : M.Smooth) (ht : V.ClosedTransported)
    (z : X) (A : Set X)
    (hS : (optima V.data.e Set.univ).Finite) (hA : (optima V.data.e (inside A)).Finite) :
    V.ImageLocusConclusion z A :=
  (V.imageLocusConclusion_iff_smooth hs z A).mpr
    (conclusion_of_two_inputs V hs (V.geometry_of_closed hs ht) A hS hA)

/-- In domain dimension at most one the two finiteness premises
are theorems, for closed test sets in any base dimension. -/
theorem imageConclusion_domain_le_one (hs : M.Smooth) (ht : V.ClosedTransported)
    (ha : V.data.a (whole X) ≤ 1) (z : X) {A : Set X} (hA : IsClosed A) :
    V.ImageLocusConclusion z A :=
  (V.imageLocusConclusion_iff_smooth hs z A).mpr
    (V.conclusion_of_geometry_domain_le_one hs (V.geometry_of_closed hs ht) ha hA)

/-- If the transported containment loci are already known to
be algebraic, no bounded class hypothesis on other variations is needed. -/
theorem conclusion_of_closed_and_families (hs : M.Smooth) (ht : V.ClosedTransported)
    (hf : ∀ Y : Subvariety X, Nonempty (ComparisonFamily V (Y : Set X)))
    {A : Set X} (hA : IsClosed A) : LocusConclusion V.data A := by
  refine conclusion_of_component_reductions V hs (V.geometry_of_closed hs ht) ?_ A hA
  intro Y
  obtain ⟨P⟩ := hf Y
  exact ComparisonFamily.ambient V Y.isClosed P

/-- Both closed-input conclusions for a fixed variation. There
is no premise about the dimension of a branch or its fibers. -/
theorem conclusion_of_comparison_families (hs : M.Smooth)
    (hc : ∀ (s : ℕ) (W : Variation M s), W.weight = 0 → W.HasBoundedComponents)
    (hf : ∀ Y : Subvariety X, Nonempty (ComparisonFamily V (Y : Set X)))
    {A : Set X} (hA : IsClosed A) : LocusConclusion V.data A := by
  have ht := V.closedTransported_of_weight_zero hc
  exact V.conclusion_of_closed_and_families hs ht hf hA

/-- Equivalent formulation by paths and ranks of holomorphic germs. -/
theorem imageConclusion_of_comparison_families (hs : M.Smooth)
    (hc : ∀ (s : ℕ) (W : Variation M s), W.weight = 0 → W.HasBoundedComponents)
    (hf : ∀ Y : Subvariety X, Nonempty (ComparisonFamily V (Y : Set X)))
    (z : X) {A : Set X} (hA : IsClosed A) : V.ImageLocusConclusion z A :=
  (V.imageLocusConclusion_iff_smooth hs z A).mpr
    (V.conclusion_of_comparison_families hs hc hf hA)

/-- For a single variation it suffices to consider the weight-zero
tensor variations attached to the integral line detectors. -/
theorem imageConclusion_of_tensor_components (hs : M.Smooth)
    (hc : ∀ m k, (V.tensorVariation m k).HasBoundedComponents)
    (hf : ∀ Y : Subvariety X, Nonempty (ComparisonFamily V (Y : Set X)))
    (z : X) {A : Set X} (hA : IsClosed A) : V.ImageLocusConclusion z A := by
  have ht := V.closedTransported_of_tensorOrbits (V.closedTensorOrbits_of_boundedComponents hc)
  exact (V.imageLocusConclusion_iff_smooth hs z A).mpr (V.conclusion_of_closed_and_families hs ht hf hA)

end Variation

/-- The outstanding universal premises on a fixed model.
No premise here is a Lean axiom. -/
structure ComparisonInputs (M : ProjectiveModel X n) : Prop where
  classes : ∀ (s : ℕ) (W : Variation M s), W.weight = 0 → W.HasBoundedComponents
  families : ∀ (s : ℕ) (W : Variation M s) (Y : Subvariety X),
    Nonempty (ComparisonFamily W (Y : Set X))

/-- Conditional. The project has no proof of the quantified premise. -/
theorem strongFiniteness_of_comparisonInputs
    (h : ∀ (X : Type) [TopologicalSpace X] [IrreducibleSpace X]
      (n : ℕ) (M : ProjectiveModel X n), M.Smooth → ComparisonInputs M) :
    StrongFiniteness := by
  intro X _ _ n M hs r V A hA
  obtain ⟨hc, hf⟩ := h X n M hs
  exact V.conclusion_of_comparison_families hs hc (hf r V) hA

end ZilberPink.Coordinates
