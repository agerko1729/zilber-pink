import ZilberPink.BoundaryFlags
import ZilberPink.PeriodClosure

/-!
# Applying the comparison argument to the period-image closure

When an irreducible model with the same reduced germs is supplied,
its singular locus gives the correct input to the finiteness
argument. The existence of that model is a separate question.
-/

namespace ZilberPink.Coordinates.Variation

open Set ComplexGerms PolarizedQuotient
open scoped Matrix.Norms.Elementwise

variable {X Y : Type} [TopologicalSpace X] [IrreducibleSpace X]
    [TopologicalSpace Y] [IrreducibleSpace Y] {n m r : ℕ}
    {M : ProjectiveModel X n} {N : ProjectiveModel Y m}
    {V : Variation M r} {z : X} {Γ : Subgroup (RationalChange r)}
    {hΓ : V.monodromyGroup z ≤ Γ}

namespace ImageFactorization

variable (D : V.ImageFactorization hΓ N)

/-- Biholomorphic comparison with the *closure* of the actual image
at each point reached by the map. The injection in the factorization
and matching dimensions alone would not imply this condition. -/
def ComparesClosure : Prop :=
  ∀ x, ∃ (j : Fin m) (C : polarizedFrames V.weight V.label (V.Q z))
    (U : Set (Mat r)) (R : sliceDomain C U),
    N.rep (D.f x) j ≠ 0 ∧ IsSliceChart Γ C U ∧
    forget Γ (sliceClass Γ C U R) = V.chosenPeriodMap hΓ x ∧
    BiholomorphicAt (N.affinePiece j (whole Y)) (N.chart j (D.f x))
      (slicePreimage Γ C U (closure (V.polarizedPeriodImage hΓ (whole X)))) R.val

variable (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u)

include hQ in
theorem closureSingular_preimage (hg : D.ComparesClosure) :
    V.chosenPeriodMap hΓ ⁻¹' V.closureSingular hΓ = D.f ⁻¹' N.coordinateSingular := by
  ext x
  obtain ⟨j, C, U, R, hj, hU, he, hb⟩ := hg x
  let S := closure (V.polarizedPeriodImage hΓ (whole X))
  have hx : sliceClass Γ C U R ∈ S := subset_closure ⟨x, mem_univ x, he.symm⟩
  simp only [mem_preimage, closureSingular, ← he, (forget_injective Γ).mem_set_image, mem_setOf_eq]
  rw [and_iff_right hx, N.mem_coordinateSingular_iff_of_biholomorphicAt hj hb]
  exact not_congr (exists_congr (regularInSlice_iff hQ hU R S))

include hQ in
theorem closureConclusion_iff (hs : M.Smooth) (hg : D.ComparesClosure) :
    V.ChosenConclusion hΓ (V.closureSingular hΓ) ↔ V.ChosenConclusion hΓ (D.ι '' N.coordinateSingular) := by
  rw [V.chosenConclusion_iff hΓ hs, V.chosenConclusion_iff hΓ hs,
    D.closureSingular_preimage hQ hg, D.preimage]

include hQ in
/-- The remaining inputs are algebraicity of transported containment,
a period model with germ comparison, and the arithmetic families. -/
theorem closureConclusion_of_families (hs : M.Smooth) (hc : Continuous D.f)
    (hg : D.ComparesClosure) (ht : V.ClosedTransported)
    (hf : ∀ W ∈ V.comparisonLoci (D.f ⁻¹' N.coordinateSingular),
      Nonempty (ComparisonFamily V (W : Set X))) :
    V.ChosenConclusion hΓ (V.closureSingular hΓ) :=
  (D.closureConclusion_iff hQ hs hg).mpr (D.singularConclusion_of_families hs hc ht hf)

include hQ in
theorem closureConclusion_projective_of_families (hs : M.Smooth) (hp : M.Projective)
    (hg : D.ComparesClosure)
    (hf : ∀ W ∈ V.comparisonLoci (D.f ⁻¹' N.coordinateSingular),
      Nonempty (ComparisonFamily V (W : Set X))) :
    V.ChosenConclusion hΓ (V.closureSingular hΓ) :=
  D.closureConclusion_of_families hQ hs (D.continuous hp hs.2) hg
    (V.closedTransported_of_projective hs.2 hp) hf

include hQ in
theorem closureConclusion_of_boundaryFlags (hs : M.Smooth) (P : M.ConePresentation)
    (hb : ∀ b ∈ P.boundary ∩ closure M.repCone, V.ExtendsFlagsAt b)
    (hc : Continuous D.f) (hg : D.ComparesClosure)
    (hf : ∀ W ∈ V.comparisonLoci (D.f ⁻¹' N.coordinateSingular),
      Nonempty (ComparisonFamily V (W : Set X))) :
    V.ChosenConclusion hΓ (V.closureSingular hΓ) :=
  D.closureConclusion_of_families hQ hs hc hg (V.closedTransported_of_boundaryFlags hs.2 P hb) hf

end ImageFactorization
end ZilberPink.Coordinates.Variation