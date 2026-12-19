import ZilberPink.GenericSliceDrops

/-!
# From point drops and lower-dimensional bounds to all defect drops
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace Variation

variable {A : ModelObj} {r : ℕ} (V : Variation A.M r)

open GenericSlice

/-- Finitely many regular functions separate the points. Each
positive-dimensional bad subvariety is swept along one of them. -/
theorem openOrbitBound_of_point_slices {k : ℕ} (f : Fin k → A.X → Line)
    (hf : ∀ i, A.M.RegularInCharts (AffineLine.model ∅) (f i))
    (hi : ∀ x y, (∀ i, f i x = f i y) → x = y)
    (he : V.data.p (whole A.X) = sdim (whole A.X))
    (hp : V.OpenPointBound) (hb : V.LowerSliceBound) : V.OpenOrbitBound := by
  obtain ⟨O,ho,⟨y,hy⟩,hh⟩ := hp
  let F := fun i => closure (V.sweptDrops (f i))
  have hd (i) : IsClosed (F i) ∧ F i ≠ univ :=
    ⟨isClosed_closure,fun hu => V.not_dense_sweptDrops (hf i) he hb (dense_iff_closure_eq.mpr hu)⟩
  obtain ⟨z,hz,_⟩ := V.exists_max_outside_countable (insert Oᶜ (range F))
    ((countable_range F).insert _) (by
      rintro _ (rfl | ⟨i,rfl⟩)
      · exact ⟨ho.isClosed_compl,fun h => h.ge (mem_univ y) hy⟩
      exact hd i)
  have hz' : z ∈ O := by by_contra h; exact hz ⟨_,Or.inl rfl,h⟩
  refine ⟨O \ ⋃ i, F i,ho.inter (isClosed_iUnion_of_finite fun i => (hd i).1).isOpen_compl,⟨z,hz',?_⟩,?_⟩
  · intro h
    obtain ⟨i,hz'⟩ := mem_iUnion.mp h
    exact hz ⟨_,Or.inr ⟨i,rfl⟩,hz'⟩
  rintro Y ⟨x,hx,hO,hn⟩
  by_contra! h
  have hy' : V.data.e Y < V.data.e (whole A.X) := by simp only [source_defect_sdim]; omega
  have hs (i) : (f i '' (Y : Set A.X)).Subsingleton := by
    by_contra hm
    exact hn (mem_iUnion.mpr ⟨i,subset_closure ⟨Y,hx,hy',hm⟩⟩)
  have hY : Y = point x := le_antisymm
    (fun t ht => hi t x fun i => hs i ⟨t,ht,rfl⟩ ⟨x,hx,rfl⟩) (singleton_subset_iff.mpr hx)
  rw [hY,V.source_defect_point,source_defect_sdim] at hy'
  have ht := hh x hO
  omega

end Variation
end
end ZilberPink.Coordinates
