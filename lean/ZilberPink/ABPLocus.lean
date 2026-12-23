import ZilberPink.GOTransport
import ZilberPink.ABPRanks

/-!
# Special subvarieties under regular period matching

When inverse images are irreducible, all special subvarieties are
inverse images. The two families in the locus conclusion correspond
exactly, without assuming the test is Zariski closed.
-/

/-!
## Regular surjections with irreducible inverse images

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

/-! ## Comparing atypical loci -/

namespace ZilberPink.Coordinates.ProjectiveModel.IrreducibleProjection

open Set

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
    [IrreducibleSpace X] [IrreducibleSpace T] {n m r : ℕ}
    {M : ProjectiveModel X n} {N : ProjectiveModel T m} {q : X → T}
    (P : M.IrreducibleProjection N q) {f : T → X} (hf : N.RegularInCharts M f)
    {V : Variation M r} (h : ∀ x, V.SamePeriodAlongPath x (f (q x))) (ht : N.Smooth)

include h ht in
theorem special_eq : V.data.special = P.pre '' (V.pullback hf).data.special := by
  let W := V.pullback hf
  let π := P.regular.imageClosure
  have hg (Y : Subvariety X) : V.data.g Y = W.data.g (π Y) :=
    (V.ranks_of_period_match hf P.regular h ht Y).1
  have hg' (Z : Subvariety T) : V.data.g (P.pre Z) = W.data.g Z := by
    rw [hg, show π (P.pre Z) = Z from P.project_pre Z]
  apply Subset.antisymm
  · intro Y hy
    have he : Y = P.pre (π Y) := by
      by_contra hn
      exact hy _ (lt_of_le_of_ne (P.le_pre_project Y) hn) ((hg' _).trans (hg Y).symm)
    refine ⟨π Y, fun Z hZ he' => ?_, he.symm⟩
    exact hy _ (he.le.trans_lt (P.pre_lt_iff.mpr hZ)) ((hg' _).trans (he'.trans (hg Y).symm))
  rintro _ ⟨Z,hZ,rfl⟩ Y hY he
  exact hZ _ (P.pre_lt_iff.mp (hY.trans_le (P.le_pre_project Y))) ((hg Y).symm.trans (he.trans (hg' Z)))

include h ht in
theorem defect_eq (Z : Subvariety T) : V.data.δ (P.pre Z) = (V.pullback hf).data.δ Z := by
  obtain ⟨_,ha,hp⟩ := V.ranks_of_period_match hf P.regular h ht (P.pre Z)
  rw [P.project_pre] at ha hp
  rw [Data.δ,ha,hp,Data.δ]

include h ht in
theorem numerical_eq : V.data.numerical = P.pre '' (V.pullback hf).data.numerical := by
  have he := P.special_eq hf h ht
  have hb := P.defect_eq hf h ht (whole T)
  rw [P.pre_whole] at hb
  have hd (Z : Subvariety T) :
      V.data.δ (P.pre Z) < V.data.δ (whole X) ↔
        (V.pullback hf).data.δ Z < (V.pullback hf).data.δ (whole T) := by
    rw [P.defect_eq hf h ht, hb]
  apply Subset.antisymm
  · rintro Y ⟨hY,hy⟩
    rw [he] at hY
    obtain ⟨Z,hZ,rfl⟩ := hY
    exact ⟨Z,⟨hZ,(hd Z).mp hy⟩,rfl⟩
  rintro _ ⟨Z,⟨hZ,hz⟩,rfl⟩
  exact ⟨he.symm ▸ mem_image_of_mem _ hZ,(hd Z).mpr hz⟩

include h ht in
theorem atypical_eq (A : Set T) :
    V.data.atypical (inside (q ⁻¹' A)) = P.pre '' (V.pullback hf).data.atypical (inside A) := by
  rw [Data.atypical, Data.atypical, image_union, P.numerical_eq hf h ht, P.special_eq hf h ht]
  congr 1
  apply Subset.antisymm
  · rintro _ ⟨⟨Z,hZ,rfl⟩,hA⟩
    exact ⟨Z,⟨hZ,P.pre_subset_iff.mp hA⟩,rfl⟩
  rintro _ ⟨Z,⟨hZ,hA⟩,rfl⟩
  exact ⟨mem_image_of_mem _ hZ,P.pre_subset_iff.mpr hA⟩

include P h ht in
theorem locusConclusion_iff (hs : M.Smooth) (A : Set T) :
    LocusConclusion V.data (q ⁻¹' A) ↔ LocusConclusion (V.pullback hf).data A := by
  simp only [LocusConclusion, P.numerical_eq hf h ht, P.atypical_eq hf h ht, P.finiteLocus_iff hs ht]

end ZilberPink.Coordinates.ProjectiveModel.IrreducibleProjection
