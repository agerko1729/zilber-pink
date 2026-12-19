import ZilberPink.ABPPreimage
import ZilberPink.ABPRanks

/-!
# Special subvarieties under regular period matching

When inverse images are irreducible, all special subvarieties are
inverse images. The two families in the locus conclusion correspond
exactly, without assuming the test is Zariski closed.
-/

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
