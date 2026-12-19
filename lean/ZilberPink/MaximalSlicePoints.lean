import ZilberPink.MaximalPointDrops
import ZilberPink.PointSliceCoordinates

/-!
# Excluding positive-dimensional defect drops using lower-dimensional slices
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace Variation

variable {A : ModelObj} {r : ℕ} (V : Variation A.M r)

open GenericSlice

theorem open_maximalPointDrops {k : ℕ} (f : Fin k → A.X → Line)
    (hf : ∀ i, A.M.RegularInCharts (AffineLine.model ∅) (f i))
    (hi : ∀ x y, (∀ i, f i x = f i y) → x = y)
    (he : V.data.p (whole A.X) = sdim (whole A.X))
    (hb : V.LowerSliceBound) :
    ∃ O : Set A.X, IsOpen O ∧ O.Nonempty ∧ ∀ x ∈ O,
      V.pointOrbitRank x < V.data.e (whole A.X) → x ∈ V.maximalPointDrops := by
  let F := fun i => closure (V.sweptDrops (f i))
  have hd (i) : IsClosed (F i) ∧ F i ≠ univ :=
    ⟨isClosed_closure,fun hu => V.not_dense_sweptDrops (hf i) he hb (dense_iff_closure_eq.mpr hu)⟩
  obtain ⟨z,hz,_⟩ := V.exists_max_outside_countable (range F)
    (countable_range F) (by rintro _ ⟨i,rfl⟩; exact hd i)
  refine ⟨(⋃ i, F i)ᶜ,(isClosed_iUnion_of_finite fun i => (hd i).1).isOpen_compl,⟨z,?_⟩,?_⟩
  · intro h
    obtain ⟨i,hz'⟩ := mem_iUnion.mp h
    exact hz ⟨_,⟨i,rfl⟩,hz'⟩
  intro x hn hx
  have ha (C : Subvariety A.X) (hxC : x ∈ (C : Set A.X)) (hc : V.data.e C < V.data.e (whole A.X)) :
      C = point x := by
    have hs (i) : (f i '' (C : Set A.X)).Subsingleton := by
      by_contra hm
      exact hn (mem_iUnion.mpr ⟨i,subset_closure ⟨C,hxC,hc,hm⟩⟩)
    exact le_antisymm (fun t ht => hi t x fun i => hs i ⟨t,ht,rfl⟩ ⟨x,hxC,rfl⟩)
      (singleton_subset_iff.mpr hxC)
  exact ⟨by rwa [V.source_defect_point],ha⟩

theorem dense_maximalPointDrops {k : ℕ} (f : Fin k → A.X → Line)
    (hf : ∀ i, A.M.RegularInCharts (AffineLine.model ∅) (f i))
    (hi : ∀ x y, (∀ i, f i x = f i y) → x = y)
    (he : V.data.p (whole A.X) = sdim (whole A.X))
    (hb : V.LowerSliceBound)
    (hn : ¬ V.OpenPointBound) (H : ℕ) :
    Dense {x ∈ V.maximalPointDrops | H < V.intrinsicHeight (point x)} := by
  obtain ⟨O,ho,hne,h⟩ := V.open_maximalPointDrops f hf hi he hb
  rw [dense_iff_inter_open]
  intro U hu hnU
  obtain ⟨x,⟨hx,hy⟩,ha,hH⟩ := V.large_point_of_dense hn H (hu.inter ho)
    (nonempty_preirreducible_inter hu ho hnU hne)
  exact ⟨x,hx,h x hy ha,hH⟩

end Variation
end
end ZilberPink.Coordinates
