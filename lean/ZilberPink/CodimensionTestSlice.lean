import ZilberPink.GenericSliceDrops

/-!
# Slicing drops of bounded codimension

A generic fiber retains the maximal orbit rank. On that
fiber a swept defect drop still has smaller defect and its
codimension cannot increase.
-/

namespace ZilberPink.Coordinates.CodimensionTest

open Function Set Filter GenericSlice
open scoped Topology
noncomputable section
variable {A : ModelObj} {r d : ℕ} (V : Variation A.M r)

def Bound (d : ℕ) (Y : Subvariety A.X) : Prop :=
  ∃ D : Set A.X, IsClosed D ∧ ¬ (Y : Set A.X) ⊆ D ∧
    ∀ Z ≤ Y, sdim Y ≤ sdim Z + d → V.data.e Z < V.data.e Y → (Z : Set A.X) ⊆ D

variable {f : A.X → Line} (hf : A.M.RegularInCharts (AffineLine.model ∅) f)

include hf in
theorem exists_slice (hn : ¬ (range f).Subsingleton) {T : Set Line} (ht : T.Countable) :
    ∃ t ∉ T, ∃ C ∈ maximalMembers (inside (f ⁻¹' {t})), sdim C < sdim (whole A.X) ∧
      V.data.a C = V.data.a (whole A.X) := by
  letI := (AffineLine.model ∅).t1
  letI := A.M.t1
  letI := A.M.noetherian
  have hne (t : Line) : f ⁻¹' {t} ≠ univ := by
    intro h
    apply hn
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    exact (show f x = t from h.ge (mem_univ x)).trans (show f y = t from h.ge (mem_univ y)).symm
  let D := (fun t => f ⁻¹' {t}) '' T
  obtain ⟨x,hx,hx'⟩ := V.exists_max_outside_countable D (ht.image _) (by
    rintro _ ⟨t,_,rfl⟩
    exact ⟨isClosed_singleton.preimage hf.continuous,hne t⟩)
  obtain ⟨C,hC,hxC⟩ := exists_maximal_inside (isClosed_singleton.preimage hf.continuous)
    (show point x ∈ inside (f ⁻¹' {f x}) from singleton_subset_iff.mpr rfl)
  refine ⟨f x,fun h => hx ⟨_,⟨_,h,rfl⟩,rfl⟩,C,hC,?_,?_⟩
  · exact sdim_strictMono A.smooth.1 (lt_of_le_of_ne (le_whole C) fun hh =>
      hne (f x) (univ_subset_iff.mp (fun _ hy => hC.1 (hh.ge hy))))
  exact le_antisymm (V.domain_mono (le_whole C)) (hx' ▸ (V.domain_isGreatest C).2 ⟨x,hxC rfl,rfl⟩)

def swept (d : ℕ) (g : A.X → Line) : Set A.X := {x | ∃ Y : Subvariety A.X,
  x ∈ (Y : Set A.X) ∧ sdim (whole A.X) ≤ sdim Y + d ∧
    V.data.e Y < V.data.e (whole A.X) ∧ ¬ (g '' (Y : Set A.X)).Subsingleton}

theorem swept_swept : Swept f (swept V d f) := by
  rintro x ⟨Y,hy,hk,hd,hn⟩
  exact ⟨Y,hy,fun _ h => ⟨Y,h,hk,hd,hn⟩,hn⟩

include hf in
theorem not_dense_swept (hb : ∀ C, sdim C < sdim (whole A.X) → Bound V d C) :
    ¬ Dense (swept V d f) := by
  intro hs
  letI := A.M.noetherian
  letI := (AffineLine.model ∅).t1
  obtain ⟨_,Y,_,_,_,hn⟩ := hs.nonempty
  have hv : ¬ (range f).Subsingleton := fun h => hn (fun _ hx _ hy => h (image_subset_range _ _ hx) (image_subset_range _ _ hy))
  obtain ⟨t,ht,C,hC,hd,ha⟩ := exists_slice V hf hv (countable_exceptions hf hs (swept_swept V))
  have hcl : f ⁻¹' {t} ⊆ closure (swept V d f ∩ f ⁻¹' {t}) := not_not.mp ht
  obtain ⟨D,hD,hDC,hbad⟩ := hb C hd
  obtain ⟨E,hE,hCE,hcov⟩ := exists_component_isolation (isClosed_singleton.preimage hf.continuous) hC
  have hsub : swept V d f ∩ f ⁻¹' {t} ⊆ D ∪ E := by
    rintro x ⟨⟨W,hx,hk,hw,_⟩,hx'⟩
    by_cases h : x ∈ E
    · exact Or.inr h
    obtain ⟨Z,hZ,hzx⟩ := exists_maximal_inside (hf.closed_fiberIn W t)
      (show point x ∈ inside (ProjectiveModel.fiberIn f W t) from singleton_subset_iff.mpr ⟨hx,hx'⟩)
    have hxZ : x ∈ (Z : Set A.X) := hzx rfl
    have hle : Z ≤ C := by
      by_contra hh
      obtain ⟨y,hy,hy₁,hy₂⟩ := Z.isIrreducible.2 _ _ C.isClosed.isOpen_compl hE.isOpen_compl
        (not_subset.mp hh) ⟨x,hxZ,h⟩
      exact (hcov (hZ.1 hy).2).elim hy₁ hy₂
    have hl := hf.fiber_dim hZ
    have hu := (sdim_strictMono (AffineLine.smooth ∅).1).monotone (le_whole (hf.imageClosure W))
    rw [AffineLine.sdim_whole] at hu
    have hh := V.domain_mono (show Z ≤ W from fun _ h => (hZ.1 h).1)
    refine Or.inl (hbad Z hle (by omega) ?_ hxZ)
    simp only [Variation.source_defect_sdim] at hw ⊢
    omega
  obtain ⟨x,hx,hx₁,hx₂⟩ := C.isIrreducible.2 _ _ hD.isOpen_compl hE.isOpen_compl
    (not_subset.mp hDC) (not_subset.mp hCE)
  exact (closure_minimal hsub (hD.union hE) (hcl (hC.1 hx))).elim hx₁ hx₂

theorem whole_bound {k : ℕ} (g : Fin k → A.X → Line)
    (hg : ∀ i, A.M.RegularInCharts (AffineLine.model ∅) (g i))
    (hi : ∀ x y, (∀ i, g i x = g i y) → x = y)
    (hd : (d:ℤ) < sdim (whole A.X)) (hb : ∀ C, sdim C < sdim (whole A.X) → Bound V d C) :
    Bound V d (whole A.X) := by
  letI := A.M.t1
  let F := fun i => closure (swept V d (g i))
  have hh (i) : IsClosed (F i) ∧ F i ≠ univ :=
    ⟨isClosed_closure,fun he => not_dense_swept V (hg i) hb (dense_iff_closure_eq.mpr he)⟩
  obtain ⟨z,hz,_⟩ := V.exists_max_outside_countable (range F) (countable_range F) (by
    rintro _ ⟨i,rfl⟩
    exact hh i)
  refine ⟨⋃ i, F i,isClosed_iUnion_of_finite (fun i => (hh i).1),?_,?_⟩
  · intro h
    obtain ⟨i,hi'⟩ := mem_iUnion.mp (h (mem_univ z))
    exact hz ⟨_,⟨i,rfl⟩,hi'⟩
  intro Y _ hk he x hx
  have hm : ∃ i, ¬ (g i '' (Y : Set A.X)).Subsingleton := by
    by_contra! ht
    have hl : Y ≤ point x := fun y hy => hi y x (fun i => ht i (mem_image_of_mem _ hy) (mem_image_of_mem _ hx))
    have hu := (sdim_strictMono A.smooth.1).monotone hl
    rw [A.point_dim] at hu
    omega
  obtain ⟨i,hv⟩ := hm
  exact mem_iUnion.mpr ⟨i,subset_closure ⟨Y,hx,hk,he,hv⟩⟩

end
end ZilberPink.Coordinates.CodimensionTest
