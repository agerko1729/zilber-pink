import ZilberPink.ChosenModel
import ZilberPink.SingularConclusion
import ZilberPink.SliceTransition

/-!
# A singularity test in lifted flag coordinates

Use the full inverse image in a coordinate slice. The test
is independent of the chosen representative. Local ramification
can make a test on a lift differ from one on a coarse quotient.
-/

namespace ZilberPink.Coordinates.Variation

open Set ComplexGerms
open scoped Matrix.Norms.Elementwise

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r)
    {z : X} {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ)

/-- A point in the image whose lifted flag germ admits no
holomorphic parametrization with holomorphic inverse. -/
def liftedSingular : Set (FlagQuotient V.label Γ) :=
  {b ∈ range (V.chosenPeriodMap hΓ) |
    ∃ C : InvertibleFrame r, flagClass V.label Γ C = b ∧
      ¬ ∃ k, RegularAt (flagSlice V.label (V.chosenImage hΓ (whole X)) C.val) 1 k}

theorem mem_liftedSingular_iff {x : X} {C : InvertibleFrame r}
    (he : V.chosenPeriodMap hΓ x = flagClass V.label Γ C) :
    V.chosenPeriodMap hΓ x ∈ V.liftedSingular hΓ ↔
      ¬ ∃ k, RegularAt (flagSlice V.label (V.chosenImage hΓ (whole X)) C.val) 1 k := by
  constructor
  · rintro ⟨_, D, hD, hbad⟩ ⟨k, hC⟩
    have ht := V.biholomorphicAt_flagSlice hΓ (whole X) C.property D.property
      (he.symm.trans hD.symm)
    exact hbad ⟨k, ht.regularAt hC⟩
  · exact fun h => ⟨⟨x, rfl⟩, C, he.symm, h⟩

namespace ImageFactorization

variable {V hΓ} {Y : Type} [TopologicalSpace Y] [IrreducibleSpace Y]
    {m : ℕ} {N : ProjectiveModel Y m} (D : V.ImageFactorization hΓ N)

/-- Comparison needed only at points hit by the period map, in
one affine chart of the model and one frame above the class. -/
def ComparesLifts : Prop :=
  ∀ x, ∃ (j : Fin m) (C : InvertibleFrame r), N.rep (D.f x) j ≠ 0 ∧
    V.chosenPeriodMap hΓ x = flagClass V.label Γ C ∧
    BiholomorphicAt (N.affinePiece j (whole Y)) (N.chart j (D.f x))
      (flagSlice V.label (V.chosenImage hΓ (whole X)) C.val) 1

theorem lifted_preimage (hg : D.ComparesLifts) :
    V.chosenPeriodMap hΓ ⁻¹' V.liftedSingular hΓ = D.f ⁻¹' N.coordinateSingular := by
  ext x
  obtain ⟨j, C, hj, he, ht⟩ := hg x
  exact (V.mem_liftedSingular_iff hΓ he).trans (N.mem_coordinateSingular_iff_of_biholomorphicAt hj ht).symm

theorem liftedConclusion_iff (hs : M.Smooth) (hg : D.ComparesLifts) :
    V.ChosenConclusion hΓ (V.liftedSingular hΓ) ↔
      V.ChosenConclusion hΓ (D.ι '' N.coordinateSingular) := by
  rw [V.chosenConclusion_iff hΓ hs, V.chosenConclusion_iff hΓ hs, D.lifted_preimage hg, D.preimage]

theorem liftedConclusion_of_families (hs : M.Smooth) (hc : Continuous D.f)
    (hg : D.ComparesLifts) (ht : V.ClosedTransported)
    (hf : ∀ W ∈ V.comparisonLoci (D.f ⁻¹' N.coordinateSingular),
      Nonempty (ComparisonFamily V (W : Set X))) :
    V.ChosenConclusion hΓ (V.liftedSingular hΓ) :=
  (D.liftedConclusion_iff hs hg).mpr (D.singularConclusion_of_families hs hc ht hf)

end ImageFactorization
end ZilberPink.Coordinates.Variation