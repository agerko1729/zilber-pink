import ZilberPink.BBTDimension
import ZilberPink.GOTransport

/-!
# Comparing the fixed-level singularity test with the algebraic image
-/

namespace ZilberPink.Coordinates.Variation

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

variable [IrreducibleSpace X] {V : Variation M r} {x z : X}

open DomainQuotient ComplexGerms
namespace AlgebraicPeriodFactor

variable {hs : M.Smooth} {hΓ : V.monodromyGroup z ≤ Γ}
  (F : V.AlgebraicPeriodFactor hs hΓ N)

variable [IrreducibleSpace T] (hd : DenseRange F.f)

include hd

theorem singular_iff (t : T) :
    (¬ ∃ k, Regular (V.periodClosure hΓ (whole X)) (F.embed (N.point t)) k) ↔
      t ∈ N.coordinateSingular := by
  rw [F.closure_eq,F.regular.imageClosure_whole hd]
  have h := F.regular_image (whole T) (t := t) (mem_univ t)
  simp only [h]
  exact not_congr ⟨fun ⟨_,h,_⟩ => h,fun h => ⟨_,h,rfl⟩⟩

theorem image_singular_iff (Y : Subvariety X) :
    (∀ u ∈ V.domainPeriodImage hΓ (V.hodgeDomain z) Y,
      ¬ ∃ k, Regular (V.periodClosure hΓ (whole X)) u k) ↔
        (F.regular.imageClosure Y : Set T) ⊆ N.coordinateSingular := by
  rw [F.image_eq Y]
  constructor
  · intro h
    apply closure_minimal _ N.isClosed_coordinateSingular
    intro t ht
    exact (F.singular_iff hd t).mp (h _ (mem_image_of_mem _ (mem_image_of_mem _ ht)))
  rintro h _ ⟨_,⟨t,ht,rfl⟩,rfl⟩
  exact (F.singular_iff hd t).mpr (h (subset_closure ht))

end AlgebraicPeriodFactor
end
end ZilberPink.Coordinates.Variation
