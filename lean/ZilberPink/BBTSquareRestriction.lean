import ZilberPink.BBTAtypical
import ZilberPink.UFSubvarietyModel
import ZilberPink.GOCoordinates

/-!
# Restriction of an algebraic period factor to its reduced image closure
-/

namespace ZilberPink.Coordinates.Variation.AlgebraicPeriodFactor

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T] [IrreducibleSpace X]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)} {V : Variation M r} {z : X}
  {hs : M.Smooth} {hΓ : V.monodromyGroup z ≤ Γ} (F : V.AlgebraicPeriodFactor hs hΓ N)

abbrev reducedImage : Subvariety T := F.regular.imageClosure (whole X)

abbrev imageModel := N.onSubvariety F.reducedImage

def intoImage (x : X) : (F.reducedImage : Set T) := ⟨F.f x,subset_closure ⟨x,mem_univ _,rfl⟩⟩

private theorem imageCoordinates : F.imageModel.SameCoordinates N Subtype.val :=
  fun y => ⟨1,one_ne_zero,(one_smul ℂ (N.rep y.val)).symm⟩

def restrictToImage : V.AlgebraicPeriodFactor hs hΓ F.imageModel where
  f := F.intoImage
  regular := F.regular
  embed := F.embed ∘ F.imageCoordinates.regular.onPoints
  closed := by
    apply F.closed.comp
    refine ⟨F.imageCoordinates.isEmbedding_points,?_⟩
    have h : range F.imageCoordinates.regular.onPoints = N.value ⁻¹' (F.reducedImage : Set T) := by
      ext t
      exact ⟨fun ⟨y,he⟩ => he ▸ (F.imageModel.value y).property,
        fun hy => ⟨F.imageModel.point ⟨N.value t,hy⟩,rfl⟩⟩
    rw [h]
    exact F.reducedImage.isClosed.preimage N.continuous_value
  eq_map := F.eq_map
  germs t := by
    obtain ⟨j,k,L,g,b,hj,hg,hb,he⟩ := F.germs t.val
    exact ⟨j,k,L,g,b,hj,hg,hb,(F.imageCoordinates.regular.onPoints.continuous.tendsto _).eventually he⟩

theorem dense_restrictToImage : DenseRange F.restrictToImage.f := by
  intro t
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
  apply closure_mono _ t.property
  rintro _ ⟨x,_,rfl⟩
  exact ⟨F.intoImage x,⟨x,rfl⟩,rfl⟩

theorem surjective_restrictToImage (he : range F.f = (F.reducedImage : Set T)) :
    Surjective F.restrictToImage.f := by
  intro t
  obtain ⟨x,hx⟩ := he.symm.subset t.property
  exact ⟨x,Subtype.ext hx⟩

/-- The ambient algebraic model need not be minimal. -/
def imageAtypical : Set (Subvariety X) :=
  letI := Subtype.irreducibleSpace F.reducedImage.isIrreducible
  V.algebraicAtypical F.restrictToImage.regular

theorem imageAtypical_eq (hl : V.DomainLevel hs z Γ) :
    F.imageAtypical = V.atypicalBySheaf hs hΓ hl := by
  letI := Subtype.irreducibleSpace F.reducedImage.isIrreducible
  exact (F.restrictToImage.atypical_eq hl F.dense_restrictToImage).symm

end
end ZilberPink.Coordinates.Variation.AlgebraicPeriodFactor
