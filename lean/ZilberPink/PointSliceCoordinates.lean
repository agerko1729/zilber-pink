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

/-- The open set may contain drops at nonoptimal points. -/
def OpenOptimalBound : Prop :=
  ∃ O : Set A.X, IsOpen O ∧ O.Nonempty ∧ ∀ x ∈ O,
    point x ∈ optima V.data.e univ → V.data.e (whole A.X) ≤ V.pointOrbitRank x

theorem optimalBound_of_pointBound (h : V.OpenPointBound) : V.OpenOptimalBound := by
  obtain ⟨O,ho,hn,hh⟩ := h
  refine ⟨O,ho,hn,fun x hx _ => ?_⟩
  have ht := hh x hx
  rw [source_defect_sdim]
  omega

/-- Finitely many regular functions separate the points. Each
positive-dimensional bad subvariety is swept along one of them. -/
theorem openOrbitBound_of_optimal_slices {k : ℕ} (f : Fin k → A.X → Line)
    (hf : ∀ i, A.M.RegularInCharts (AffineLine.model ∅) (f i))
    (hi : ∀ x y, (∀ i, f i x = f i y) → x = y)
    (he : V.data.p (whole A.X) = sdim (whole A.X))
    (hp : V.OpenOptimalBound) (hb : V.LowerSliceBound) : V.OpenOrbitBound := by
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
  have ha (C : Subvariety A.X) (hxC : x ∈ (C : Set A.X)) (hc : V.data.e C < V.data.e (whole A.X)) :
      C = point x := by
    have hs (i) : (f i '' (C : Set A.X)).Subsingleton := by
      by_contra hm
      exact hn (mem_iUnion.mpr ⟨i,subset_closure ⟨C,hxC,hc,hm⟩⟩)
    exact le_antisymm (fun t ht => hi t x fun i => hs i ⟨t,ht,rfl⟩ ⟨x,hxC,rfl⟩)
      (singleton_subset_iff.mpr hxC)
  rw [ha Y hx hy'] at hy'
  have hopt : point x ∈ optima V.data.e univ := by
    refine ⟨mem_univ _,fun C _ hc => lt_of_not_ge fun hb' => ?_⟩
    exact hc.ne' (ha C (hc.le rfl) (hb'.trans_lt hy'))
  rw [V.source_defect_point] at hy'
  exact hy'.not_ge (hh x hO hopt)

theorem openOrbitBound_of_point_slices {k : ℕ} (f : Fin k → A.X → Line)
    (hf : ∀ i, A.M.RegularInCharts (AffineLine.model ∅) (f i))
    (hi : ∀ x y, (∀ i, f i x = f i y) → x = y)
    (he : V.data.p (whole A.X) = sdim (whole A.X))
    (hp : V.OpenPointBound) (hb : V.LowerSliceBound) : V.OpenOrbitBound :=
  V.openOrbitBound_of_optimal_slices f hf hi he (V.optimalBound_of_pointBound hp) hb

end Variation
end
end ZilberPink.Coordinates
