import ZilberPink.GenericSlicePeriod
import ZilberPink.GenericSliceDensity
import ZilberPink.PointDenseDrops
import ZilberPink.UFFiberDimension

/-!
# Intersecting source defect drops with one general fiber
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace Variation

variable {A : ModelObj} {r : ℕ} (V : Variation A.M r)

open GenericSlice
variable {f : A.X → Line} (hf : A.M.RegularInCharts (AffineLine.model ∅) f)

def sweptDrops (g : A.X → Line) : Set A.X := {x | ∃ Y : Subvariety A.X,
  x ∈ (Y : Set A.X) ∧ V.data.e Y < V.data.e (whole A.X) ∧ ¬ (g '' (Y : Set A.X)).Subsingleton}

theorem swept_sweptDrops : Swept f (V.sweptDrops f) := by
  rintro x ⟨Y,hy,hd,hn⟩
  exact ⟨Y,hy,fun _ h => ⟨Y,h,hd,hn⟩,hn⟩

def LowerSliceBound : Prop :=
  ∀ C : Subvariety A.X, sdim C < sdim (whole A.X) → V.data.p C = sdim C →
    ∃ D : Set A.X, IsClosed D ∧ D ⊂ (C : Set A.X) ∧
      ∀ Z ≤ C, V.data.e Z < V.data.e C → (Z : Set A.X) ⊆ D

include hf in
theorem not_dense_sweptDrops (he : V.data.p (whole A.X) = sdim (whole A.X))
    (hb : V.LowerSliceBound) : ¬ Dense (V.sweptDrops f) := by
  intro hs
  letI := A.M.noetherian
  letI := (AffineLine.model ∅).t1
  obtain ⟨_,Y,_,_,hn⟩ := hs.nonempty
  have hv : ¬ (range f).Subsingleton := fun h => hn (fun _ hx _ hy => h (image_subset_range _ _ hx) (image_subset_range _ _ hy))
  obtain ⟨t,ht,C,hC,hd,hp,ha⟩ := V.exists_immersive_slice hf he hv (countable_exceptions hf hs V.swept_sweptDrops)
  have hcl : f ⁻¹' {t} ⊆ closure (V.sweptDrops f ∩ f ⁻¹' {t}) := not_not.mp ht
  obtain ⟨D,hD,hDC,hbad⟩ := hb C hd hp
  obtain ⟨E,hE,hCE,hcov⟩ := exists_component_isolation (isClosed_singleton.preimage hf.continuous) hC
  have hsub : V.sweptDrops f ∩ f ⁻¹' {t} ⊆ D ∪ E := by
    rintro x ⟨⟨W,hx,hw,_⟩,hx'⟩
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
    refine Or.inl (hbad Z hle ?_ hxZ)
    have hl := hf.fiber_dim hZ
    have hu := (sdim_strictMono (AffineLine.smooth ∅).1).monotone (le_whole (hf.imageClosure W))
    rw [AffineLine.sdim_whole] at hu
    have hh := V.domain_mono (show Z ≤ W from fun _ h => (hZ.1 h).1)
    simp only [source_defect_sdim] at hw ⊢
    omega
  obtain ⟨x,hx,hx₁,hx₂⟩ := C.isIrreducible.2 _ _ hD.isOpen_compl hE.isOpen_compl
    (not_subset.mp hDC.not_ge) (not_subset.mp hCE)
  exact (closure_minimal hsub (hD.union hE) (hcl (hC.1 hx))).elim hx₁ hx₂

end Variation
end
end ZilberPink.Coordinates
