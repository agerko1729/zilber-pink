import ZilberPink.GOTransport

/-!
# Regular surjections with irreducible inverse images

Taking inverse images is an order embedding on subvarieties.
Its left inverse takes the Zariski closure of the image.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T] {n m : ℕ}
    {M : ProjectiveModel X n} {N : ProjectiveModel T m} {q : X → T}

structure IrreducibleProjection (M : ProjectiveModel X n) (N : ProjectiveModel T m) (q : X → T) : Prop where
  regular : M.RegularInCharts N q
  onto : Function.Surjective q
  irreducible : ∀ Z : Subvariety T, IsIrreducible (q ⁻¹' (Z : Set T))

namespace IrreducibleProjection

variable (P : M.IrreducibleProjection N q)

def pre (Z : Subvariety T) : Subvariety X :=
  ⟨q ⁻¹' (Z : Set T), P.irreducible Z, Z.isClosed.preimage P.regular.continuous⟩

include P in
theorem pre_subset_iff {A B : Set T} : q ⁻¹' A ⊆ q ⁻¹' B ↔ A ⊆ B :=
  ⟨fun h t ht => by obtain ⟨x,rfl⟩ := P.onto t; exact h ht, preimage_mono⟩

theorem pre_le_iff {A B : Subvariety T} : P.pre A ≤ P.pre B ↔ A ≤ B := P.pre_subset_iff

theorem pre_lt_iff {A B : Subvariety T} : P.pre A < P.pre B ↔ A < B := by
  simp only [lt_iff_le_not_ge, P.pre_le_iff]

@[simp] theorem project_pre (Z : Subvariety T) : P.regular.imageClosure (P.pre Z) = Z := by
  apply SetLike.coe_injective
  change closure (q '' (q ⁻¹' (Z : Set T))) = _
  rw [P.onto.image_preimage, Z.isClosed.closure_eq]

theorem pre_injective : Function.Injective P.pre := Function.LeftInverse.injective P.project_pre

theorem le_pre_project (Y : Subvariety X) : Y ≤ P.pre (P.regular.imageClosure Y) :=
  fun _ hx => subset_closure (mem_image_of_mem _ hx)

@[simp] theorem pre_whole [IrreducibleSpace X] [IrreducibleSpace T] :
    P.pre (whole T) = whole X := SetLike.coe_injective rfl

theorem maxima_eq (U : Set (Subvariety T)) : maximalMembers (P.pre '' U) = P.pre '' maximalMembers U := by
  apply Subset.antisymm
  · rintro _ ⟨⟨Y,hY,rfl⟩,hm⟩
    exact ⟨Y,⟨hY,fun Z hZ he => hm _ (mem_image_of_mem _ hZ) (P.pre_lt_iff.mpr he)⟩,rfl⟩
  rintro _ ⟨Y,⟨hY,hm⟩,rfl⟩
  refine ⟨mem_image_of_mem _ hY, ?_⟩
  rintro _ ⟨Z,hZ,rfl⟩ he
  exact hm Z hZ (P.pre_lt_iff.mp he)

theorem finiteLocus_iff [IrreducibleSpace X] [IrreducibleSpace T] (hs : M.Smooth) (ht : N.Smooth)
    (U : Set (Subvariety T)) : FiniteLocus (P.pre '' U) ↔ FiniteLocus U := by
  constructor
  · intro h
    have hf := h.1
    rw [P.maxima_eq] at hf
    exact finiteLocus_of_finite_max ht.1 U (hf.of_finite_image P.pre_injective.injOn)
  intro h
  apply finiteLocus_of_finite_max hs.1 _
  rw [P.maxima_eq]
  exact h.1.image _

end IrreducibleProjection
end ZilberPink.Coordinates.ProjectiveModel
