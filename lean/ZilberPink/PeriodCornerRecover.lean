import ZilberPink.PeriodCornerContinuous

/-!
# Clusters of limiting periods already occur on the punctured chart
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open ComplexGerms Module
variable {n k : ℕ} {x : Vec n} {S : Set (Vec n)}

namespace ArcResolution

variable {Y : Type} [TopologicalSpace Y] [Nonempty Y] [T2Space Y]
    {I : Set (Fin n)} {q : Vec n → Y} {v : Vec n} {b : Y}

omit [T2Space Y] in
theorem cluster_of_limits (h : MapClusterPt b (𝓝[extended I q] v) (limit I q)) :
    MapClusterPt b (𝓝[box I] v) q := by
  apply mapClusterPt_iff_frequently.mpr
  intro U hU hn
  obtain ⟨D,hd,ho,hb⟩ := mem_nhds_iff.mp hU
  apply mapClusterPt_iff_frequently.mp h D (ho.mem_nhds hb)
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [(eventually_nhdsWithin_iff.mp hn).eventually_nhds] with t ht he
  haveI := mem_closure_iff_nhdsWithin_neBot.mp (closure_mono (region_subset_box I) (ball_sub_region he.1))
  exact ho.isClosed_compl.mem_of_tendsto he.2 ((eventually_nhdsWithin_iff.mpr ht).mono fun _ h h' => h (hd h'))

theorem ClusterTest.lift_limit (h : ClusterTest I q) {F : Ultrafilter Y} {K : Set (Vec n)}
    (hf : (F : Filter _) ≤ 𝓝 b) (hk : IsCompact K) (hs : K ⊆ Metric.ball 0 1)
    (hm : limit I q '' (K ∩ extended I q) ∈ F) :
    ∃ t ∈ K ∩ extended I q, limit I q t = b ∧ (F : Filter _) ≤ Filter.map (limit I q) (𝓝 t) := by
  let G := Ultrafilter.ofComapInfPrincipal hm
  have hG : K ∩ extended I q ∈ G := Ultrafilter.ofComapInfPrincipal_mem hm
  have he : G.map (limit I q) = F := Ultrafilter.ofComapInfPrincipal_eq_of_map hm
  obtain ⟨t,ht,hl⟩ := hk.ultrafilter_le_nhds G (le_principal_iff.mpr (mem_of_superset hG inter_subset_left))
  have hd : (F : Filter _) ≤ Filter.map (limit I q) (𝓝[extended I q] t) := by
    rw [← he]
    exact map_mono (le_inf hl (le_principal_iff.mpr (mem_of_superset hG inter_subset_right)))
  have hc : MapClusterPt b (𝓝[extended I q] t) (limit I q) := by
    apply mapClusterPt_iff_frequently.mpr
    intro U hu hn
    exact (Filter.nonempty_of_mem (inter_mem (hf hu) (show Uᶜ ∈ (F : Filter _) from hd hn))).elim fun _ h => h.2 h.1
  obtain ⟨hv,he⟩ := limit_eq (hs ht) (h t (hs ht) b (cluster_of_limits hc))
  exact ⟨t,⟨ht,hv⟩,he,hd.trans (map_mono nhdsWithin_le_nhds)⟩

end ArcResolution
end
end ZilberPink.Coordinates
