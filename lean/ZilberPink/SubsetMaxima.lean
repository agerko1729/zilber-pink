import ZilberPink.AnalyticCover
import ZilberPink.OrbitSheet

/-!
# Maximal ranks on a connected part of a subvariety

A cover on a subset suffices if the two global ranks are
bounded there. A regular point whose own group controls a
relative neighborhood must then have maximal ranks.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set Module
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r)
    {Y : Subvariety X} {S : Set X} {i x y : X}

theorem exists_maxima_near_of_subset (hS : V.RanksDominated Y S)
    (hc : AnalyticCover M S) (hx : x ∈ S) {P : X → Prop} (hp : M.Near x P) :
    ∃ y ∈ S, P y ∧ V.dimPointLie y = V.data.g Y ∧ V.pointOrbitRank y = V.data.a Y := by
  obtain ⟨C, ha⟩ := hc
  obtain ⟨j, t, ht, rfl⟩ := C.covers hx
  obtain ⟨hb, hd⟩ := V.ranks_on_subset_charts hS C
    (fun k => V.localRanks_of_connected (ha k).1 (ha k).2.1 (ha k).2.2) j
  have hn := (M.eventually_point_iff _ (fun u => P (M.value u))).mpr hp
  have h := (ProjectiveModel.continuousOn_point_of_plots (ha j).2.2).restrict
  obtain ⟨z, hg, hz⟩ := ((mem_closure_iff_frequently.mp (hd ⟨t, ht⟩)).and_eventually
    ((h.tendsto ⟨t, ht⟩).eventually hn)).exists
  exact ⟨_, C.lands j z.property, hz, hg, (hb z z.property).2.2 hg⟩

omit [IrreducibleSpace X] in
theorem rank_le_of_marked_subset (hx : x ∈ V.patch i) (hy : y ∈ V.patch i)
    (hle : V.markedGroup i x ⊆ V.markedGroup i y) :
    V.dimPointLie x ≤ V.dimPointLie y ∧
    V.pointOrbitRank x ≤ Filtered.rank (parabolicSpace V.label (V.H i x)) (V.chartLieSpace hy) := by
  have hL : V.chartLieSpace hx ≤ V.chartLieSpace hy :=
    lieSpace_mono (V.markedGroup_rational hx) (V.markedGroup_rational hy) hle
  refine ⟨(V.chart_finrank hx).le.trans ((Submodule.finrank_mono hL).trans_eq (V.chart_finrank hy).symm), ?_⟩
  rw [V.chart_orbitRank hx]
  exact Filtered.rank_mono _ hL

theorem maxima_of_groupGerm (hS : V.RanksDominated Y S) (hc : AnalyticCover M S)
    (hx : x ∈ S) (hi : x ∈ V.patch i) (hg : V.GroupGerm Y i (V.markedGroup i x) x) :
    V.dimPointLie x = V.data.g Y ∧ V.pointOrbitRank x = V.data.a Y := by
  obtain ⟨y, hy, hv, hm, _⟩ := V.exists_maxima_near_of_subset hS hc hx hg
  obtain ⟨hiy, hle⟩ := hv (hS.1 hy)
  have he := (V.rank_le_of_marked_subset hiy hi hle).1
  have hmx : V.dimPointLie x = V.data.g Y :=
    le_antisymm ((V.group_isGreatest Y).2 ⟨x, hS.1 hx, rfl⟩) (hm.symm.le.trans he)
  refine ⟨hmx, ?_⟩
  obtain ⟨C, ha⟩ := hc
  obtain ⟨j, t, ht, rfl⟩ := C.covers hx
  exact ((V.ranks_on_subset_charts hS C
    (fun k => V.localRanks_of_connected (ha k).1 (ha k).2.1 (ha k).2.2) j).1 t ht).2.2 hmx

end ZilberPink.Coordinates.Variation
