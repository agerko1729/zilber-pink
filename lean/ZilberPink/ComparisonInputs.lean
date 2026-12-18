import ZilberPink.ComparisonFamilies
import ZilberPink.DomainGeometry
import ZilberPink.ImageConclusion
import ZilberPink.LowDomainOptima

/-!
# Reduction to connected analytic covers, bounded classes and arithmetic families

The two local dimension comparisons now follow from the first
two geometric inputs. The existence of the three kinds of
presentations in general is still open in this library.
-/

namespace ZilberPink.Coordinates

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r)

namespace Variation

/-- The two optimality inputs refer to the whole base and the
specified test set. This version works for arbitrary test sets. -/
theorem imageConclusion_of_finite_optima (hs : M.Smooth)
    (hd : ∀ Y : Subvariety X, AnalyticCover M (Y : Set X)) (ht : V.ClosedTransported)
    (z : X) (A : Set X)
    (hS : (optima V.data.e Set.univ).Finite) (hA : (optima V.data.e (inside A)).Finite) :
    V.ImageLocusConclusion z A :=
  (V.imageLocusConclusion_iff hd z A).mpr
    (conclusion_of_two_inputs V hs (V.geometry_of_covers_and_closed hs hd ht) A hS hA)

/-- In domain dimension at most one the two finiteness premises
are theorems, for closed test sets in any base dimension. -/
theorem imageConclusion_domain_le_one (hs : M.Smooth)
    (hd : ∀ Y : Subvariety X, AnalyticCover M (Y : Set X)) (ht : V.ClosedTransported)
    (ha : V.data.a (whole X) ≤ 1) (z : X) {A : Set X} (hA : IsClosed A) :
    V.ImageLocusConclusion z A :=
  (V.imageLocusConclusion_iff hd z A).mpr
    (V.conclusion_of_geometry_domain_le_one hs (V.geometry_of_covers_and_closed hs hd ht) ha hA)

/-- Both closed-input conclusions for a fixed variation. There
is no premise about the dimension of a branch or its fibers. -/
theorem conclusion_of_comparison_families (hs : M.Smooth)
    (hd : ∀ Y : Subvariety X, AnalyticCover M (Y : Set X))
    (hc : ∀ (s : ℕ) (W : Variation M s), W.weight = 0 → W.HasBoundedPresentation)
    (hf : ∀ Y : Subvariety X, Nonempty (ComparisonFamily V (Y : Set X)))
    {A : Set X} (hA : IsClosed A) : LocusConclusion V.data A := by
  have ht := V.closedTransported_of_weight_zero (fun s W hw => (hc s W hw).hasBoundedComponents)
  refine conclusion_of_component_reductions V hs (V.geometry_of_covers_and_closed hs hd ht) ?_ A hA
  intro Y
  obtain ⟨P⟩ := hf Y
  exact ComparisonFamily.ambient V Y.isClosed P

/-- Equivalent formulation by paths and ranks of holomorphic germs. -/
theorem imageConclusion_of_comparison_families (hs : M.Smooth)
    (hd : ∀ Y : Subvariety X, AnalyticCover M (Y : Set X))
    (hc : ∀ (s : ℕ) (W : Variation M s), W.weight = 0 → W.HasBoundedPresentation)
    (hf : ∀ Y : Subvariety X, Nonempty (ComparisonFamily V (Y : Set X)))
    (z : X) {A : Set X} (hA : IsClosed A) : V.ImageLocusConclusion z A :=
  (V.imageLocusConclusion_iff hd z A).mpr
    (V.conclusion_of_comparison_families hs hd hc hf hA)

end Variation

/-- The outstanding universal premises on a fixed model.
No premise here is a Lean axiom. -/
structure ComparisonInputs (M : ProjectiveModel X n) : Prop where
  covers : ∀ Y : Subvariety X, AnalyticCover M (Y : Set X)
  classes : ∀ (s : ℕ) (W : Variation M s), W.weight = 0 → W.HasBoundedPresentation
  families : ∀ (s : ℕ) (W : Variation M s) (Y : Subvariety X),
    Nonempty (ComparisonFamily W (Y : Set X))

/-- Conditional. The project has no proof of the quantified premise. -/
theorem strongFiniteness_of_comparisonInputs
    (h : ∀ (X : Type) [TopologicalSpace X] [IrreducibleSpace X]
      (n : ℕ) (M : ProjectiveModel X n), M.Smooth → ComparisonInputs M) :
    StrongFiniteness := by
  intro X _ _ n M hs r V A hA
  obtain ⟨hd, hc, hf⟩ := h X n M hs
  exact V.conclusion_of_comparison_families hs hd hc (hf r V) hA

end ZilberPink.Coordinates
