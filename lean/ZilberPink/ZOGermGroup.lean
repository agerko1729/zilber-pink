import ZilberPink.SmoothMarkedDescent

/-!
# The generic point group of a parametrized germ in a fixed marking

This is the intersection of all local bounds. At a parametrized
point it is attained, and on a smooth ambient model it realizes
the generic Lie and flag dimensions of the subvariety.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n d r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {Y : Subvariety X} {i x : X}

def germGroup (Y : Subvariety X) (i x : X) : Set (Mat r) :=
  ⋂ G ∈ {G | V.GroupGerm Y i G x}, G

theorem germGroup_subset {G : Set (Mat r)} (h : V.GroupGerm Y i G x) :
    V.germGroup Y i x ⊆ G :=
  fun _ h' => mem_iInter₂.mp h' G h

theorem germGroup_attained (P : M.LocalPlot (Y : Set X) x d) (hi : x ∈ V.patch i) :
    ∃ y ∈ (Y : Set X), y ∈ V.patch i ∧ V.germGroup Y i x = V.markedGroup i y ∧
      V.GroupGerm Y i (V.markedGroup i y) x := by
  obtain ⟨y,hy,hiy,he⟩ := V.exists_groupGerm_test P hi
  have ht := he.self (P.center ▸ P.lands.self_of_nhds)
  have h := (ht _).mpr Subset.rfl
  refine ⟨y,hy,hiy,Subset.antisymm (V.germGroup_subset h) ?_,h⟩
  exact fun _ hv => mem_iInter₂.mpr fun G hG => (ht G).mp hG hv

theorem germGroup_maximal [IrreducibleSpace X] (hs : M.Smooth)
    (P : M.LocalPlot (Y : Set X) x d) (hi : x ∈ V.patch i) :
    ∃ y ∈ (Y : Set X), ∃ hy : y ∈ V.patch i,
      V.germGroup Y i x = V.markedGroup i y ∧ V.GroupGerm Y i (V.markedGroup i y) x ∧
      V.dimPointLie y = V.data.g Y ∧ V.pointOrbitRank y = V.data.a Y ∧
      Filtered.rank (parabolicSpace V.label (V.H i x)) (V.chartLieSpace hy) = V.data.a Y := by
  obtain ⟨y,hy,hiy,he,h⟩ := V.germGroup_attained P hi
  obtain ⟨z,hz,hiz,h',_,hg,ha,hr⟩ :=
    V.exists_max_group_near_smooth hs (P.center ▸ P.lands.self_of_nhds) hi h
  have hl : V.chartLieSpace hiz ≤ V.chartLieSpace hiy := lieSpace_mono _ _ (h' hz).2
  have hd : Module.finrank ℂ (V.chartLieSpace hiy) ≤ Module.finrank ℂ (V.chartLieSpace hiz) := by
    rw [← V.chart_finrank hiy,← V.chart_finrank hiz]
    change V.dimPointLie y ≤ V.dimPointLie z
    rw [hg]
    exact (V.group_isGreatest Y).2 ⟨y,hy,rfl⟩
  have hh := Submodule.eq_of_le_of_finrank_eq hl (le_antisymm (Submodule.finrank_mono hl) hd)
  have hle := (V.markedGroup_rational hiz).pointGroup_subset_of_lie (V.polarized i y hiy).basis hh.ge
  exact ⟨z,hz,hiz,he.trans (Subset.antisymm hle (h' hz).2),h.mono hle,hg,ha,hr⟩

end ZilberPink.Coordinates.Variation
