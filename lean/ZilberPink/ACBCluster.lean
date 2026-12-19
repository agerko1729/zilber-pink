import ZilberPink.ACBBounds

/-!
# A simultaneous maximum at a puncture

In a compact target one cluster point simultaneously
maximizes every scalar function satisfying a harmonic
maximum principle along the punctured disk.
-/

namespace ZilberPink.Coordinates.PuncturedLine

open Filter Set
open scoped Topology

theorem exists_simultaneous_max {Y ι : Type*} [TopologicalSpace Y] [T2Space Y]
    {K : Set Y} (hk : IsCompact K) {f : ℂ → Y} (hf : ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z ∈ K)
    (u : ι → Y → ℝ) (hc : ∀ i, Continuous (u i))
    (hm : ∀ i, ∀ᶠ z in 𝓝[≠] (0 : ℂ), ContinuousAt (u i ∘ f) z ∧ MaximumGerm (u i ∘ f) z) :
    ∃ y, MapClusterPt y (𝓝[≠] (0 : ℂ)) f ∧
      ∀ x, MapClusterPt x (𝓝[≠] (0 : ℂ)) f → ∀ i, u i x ≤ u i y := by
  classical
  let L := 𝓝[≠] (0 : ℂ)
  let S := {x | MapClusterPt x L f}
  have hS : IsCompact S := hk.of_isClosed_subset isClosed_setOf_clusterPt
    (fun _ hx => hk.isClosed.mem_of_mapClusterPt hx hf)
  obtain ⟨x,_,hx⟩ := hk.exists_mapClusterPt_of_frequently hf.frequently
  have hn : S.Nonempty := ⟨x,hx⟩
  choose p hp hmax using fun i => hS.exists_isMaxOn hn (hc i).continuousOn
  let T := fun i => {x | u i (p i) ≤ u i x}
  have hT (i) : IsClosed (T i) := isClosed_le continuous_const (hc i)
  have hb (i) : ∃ B : ℝ, ∀ᶠ z in L, ContinuousAt (u i ∘ f) z ∧
      MaximumGerm (u i ∘ f) z ∧ (u i ∘ f) z ≤ B := by
    obtain ⟨B,hB⟩ := (hk.image (hc i)).bddAbove
    exact ⟨B, ((hm i).and hf).mono fun _ h => ⟨h.1.1,h.1.2,hB (mem_image_of_mem _ h.2)⟩⟩
  have hfinite (s : Finset ι) : (S ∩ ⋂ i ∈ s, T i).Nonempty := by
    let a := fun x => ∑ i ∈ s, u i x
    have ha : Continuous a := continuous_finsetSum s fun i _ => hc i
    obtain ⟨y,hy,hm'⟩ := hS.exists_isMaxOn hn ha.continuousOn
    have he : ∑ i ∈ s, u i (p i) ≤ a y := by
      apply le_of_forall_gt_imp_ge_of_dense
      intro m hlt
      apply sum_cluster_bound s (fun i => u i ∘ f) hb
        (fun i => MapClusterPt.continuousAt_comp (hc i).continuousAt (hp i))
      by_contra! hh
      obtain ⟨z,hz,hz'⟩ := (hk.inter_right (isClosed_le continuous_const ha)).exists_mapClusterPt_of_frequently
        ((hh.and_eventually hf).mono fun t ht => show f t ∈ K ∩ {z | m ≤ a z} from ⟨ht.2,ht.1.le⟩)
      exact hlt.not_ge (hz.2.trans (hm' hz'))
    refine ⟨y,hy,mem_iInter₂.mpr fun i hi => ?_⟩
    change u i (p i) ≤ u i y
    by_contra! hl
    exact he.not_gt (Finset.sum_lt_sum (fun j _ => hmax j hy) ⟨i,hi,hl⟩)
  obtain ⟨y,hy,hy'⟩ := hS.inter_iInter_nonempty T hT hfinite
  exact ⟨y,hy,fun _ h i => (hmax i h).trans (mem_iInter.mp hy' i)⟩

end ZilberPink.Coordinates.PuncturedLine
