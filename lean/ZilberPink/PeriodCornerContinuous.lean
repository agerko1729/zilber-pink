import ZilberPink.PeriodCornerExtension

/-!
# Continuity and openness on the domain of limiting periods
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

variable [LocallyCompactSpace Y] (h : ClusterTest I q)
include h

theorem ClusterTest.near (hv : v ∈ extended I q) {S : Set Y} (hS : S ∈ 𝓝 (limit I q v)) :
    ∀ᶠ t in 𝓝 v, t ∈ extended I q ∧ limit I q t ∈ S := by
  obtain ⟨K,hK,hs,hc⟩ := LocallyCompactSpace.local_compact_nhds _ _ hS
  have hu := eventually_nhdsWithin_iff.mp (hv.2.eventually hK)
  filter_upwards [hu.eventually_nhds,Metric.isOpen_ball.eventually_mem hv.1] with u hu ht
  haveI := mem_closure_iff_nhdsWithin_neBot.mp (closure_mono (region_subset_box I) (ball_sub_region ht))
  obtain ⟨b,hb,he⟩ := hc.exists_mapClusterPt_of_frequently (eventually_nhdsWithin_iff.mpr hu).frequently
  obtain ⟨ht',he'⟩ := limit_eq ht (h u ht b he)
  exact ⟨ht',he'.symm ▸ hs hb⟩

theorem ClusterTest.isOpen : IsOpen (extended I q) :=
  isOpen_iff_mem_nhds.mpr fun _ hv => (h.near hv univ_mem).mono fun _ ht => ht.1

theorem ClusterTest.continuous (hv : v ∈ extended I q) : ContinuousAt (limit I q) v :=
  fun _ hS => (h.near hv hS).mono fun _ ht => ht.2

end ArcResolution
end
end ZilberPink.Coordinates
