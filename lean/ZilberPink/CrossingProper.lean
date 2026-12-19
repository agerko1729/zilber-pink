import ZilberPink.DivisorGeometryPeriod

/-!
# A proper continuous extension on its domain of limits

If every cluster value at the boundary is a genuine limit,
the map extends to an open subset of the compactification.
Compact sets in the target have closed inverse images there
even in the topology of the whole compactification.
-/

namespace ZilberPink

open Filter Set
open scoped Topology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {U : Set X} {f : X → Y}

structure PartialLimits (U : Set X) (f : X → Y) where
  B : Set X
  isOpen : IsOpen B
  subset : U ⊆ B
  g : X → Y
  agrees : EqOn g f U
  continuous : ∀ x ∈ B, ContinuousAt g x
  closed : ∀ K, IsCompact K → IsClosed (B ∩ g ⁻¹' K)

namespace PartialLimits

private theorem transfer_cluster (hd : Dense U) {B : Set X} {g : X → Y}
    (ht : ∀ x ∈ B, Tendsto f (𝓝[U] x) (𝓝 (g x)))
    {x : X} {y : Y} (h : MapClusterPt y (𝓝[B] x) g) : MapClusterPt y (𝓝[U] x) f := by
  apply mapClusterPt_iff_frequently.mpr
  intro S hS hn
  obtain ⟨O,hsub,ho,hy⟩ := mem_nhds_iff.mp hS
  have he : ∀ᶠ z in 𝓝[B] x, g z ∉ O := by
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [(eventually_nhdsWithin_iff.mp hn).eventually_nhds] with z hz hz'
    haveI := mem_closure_iff_nhdsWithin_neBot.mp (hd z)
    apply ho.isClosed_compl.mem_of_tendsto (ht z hz')
    exact (eventually_nhdsWithin_iff.mpr hz).mono fun _ h h' => h (hsub h')
  exact (mapClusterPt_iff_frequently.mp h O (ho.mem_nhds hy)) he

theorem of_cluster [LocallyCompactSpace Y] [T2Space Y] (hd : Dense U) (hc : ContinuousOn f U)
    (hlim : ∀ x y, MapClusterPt y (𝓝[U] x) f → Tendsto f (𝓝[U] x) (𝓝 y)) :
    Nonempty (PartialLimits U f) := by
  classical
  let B := {x | ∃ y, Tendsto f (𝓝[U] x) (𝓝 y)}
  let g := fun x => if h : x ∈ B then h.choose else f x
  have hBU : U ⊆ B := fun x hx => ⟨f x,hc x hx⟩
  have ht (x) (hx : x ∈ B) : Tendsto f (𝓝[U] x) (𝓝 (g x)) := by
    rw [show g x = hx.choose from dif_pos hx]
    exact hx.choose_spec
  have hb : IsOpen B := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨K,hK,_,hk⟩ := LocallyCompactSpace.local_compact_nhds (g x) _ univ_mem
    have he := eventually_nhdsWithin_iff.mp ((ht x hx).eventually hK)
    filter_upwards [he.eventually_nhds] with y hy
    haveI := mem_closure_iff_nhdsWithin_neBot.mp (hd y)
    obtain ⟨b,_,he⟩ := hk.exists_mapClusterPt_of_frequently (eventually_nhdsWithin_iff.mpr hy).frequently
    exact ⟨b,hlim y b he⟩
  have hcg (x) (hx : x ∈ B) : ContinuousAt g x := by
    intro S hS
    obtain ⟨D,hD,hcl,hsub⟩ := exists_mem_nhds_isClosed_subset hS
    have hh := eventually_nhdsWithin_iff.mp ((ht x hx).eventually hD)
    change ∀ᶠ t in 𝓝 x, g t ∈ S
    filter_upwards [hb.eventually_mem hx,hh.eventually_nhds] with t ht' hh
    haveI := mem_closure_iff_nhdsWithin_neBot.mp (hd t)
    exact hsub (hcl.mem_of_tendsto (ht t ht') (eventually_nhdsWithin_iff.mpr hh))
  refine ⟨⟨B,hb,hBU,g,?_,hcg,fun K hK => isClosed_of_closure_subset fun x hx => ?_⟩⟩
  · intro x hx
    haveI := mem_closure_iff_nhdsWithin_neBot.mp (hd x)
    exact tendsto_nhds_unique (ht x (hBU hx)) (hc x hx)
  have hfreq : ∃ᶠ t in 𝓝[B] x, g t ∈ K := by
    intro hn
    exact (mem_closure_iff_frequently.mp hx) ((eventually_nhdsWithin_iff.mp hn).mono fun _ h h' => h h'.1 h'.2)
  obtain ⟨b,hb,h⟩ := hK.exists_mapClusterPt_of_frequently hfreq
  have hh := hlim x b (transfer_cluster hd ht h)
  have hxB : x ∈ B := ⟨b,hh⟩
  haveI := mem_closure_iff_nhdsWithin_neBot.mp (hd x)
  exact ⟨hxB,show g x ∈ K from (tendsto_nhds_unique hh (ht x hxB)) ▸ hb⟩

theorem image_eq_closure [LocallyCompactSpace Y] [T2Space Y] [CompactSpace X]
    (P : PartialLimits U f) (hd : Dense U) : P.g '' P.B = closure (f '' U) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x,hx,rfl⟩
    haveI := mem_closure_iff_nhdsWithin_neBot.mp (hd x)
    exact isClosed_closure.mem_of_tendsto (P.continuous x hx).continuousWithinAt
      (eventually_mem_nhdsWithin.mono fun t ht => subset_closure ⟨t,ht,(P.agrees ht).symm⟩)
  intro y hy
  obtain ⟨K,hK,_,hk⟩ := LocallyCompactSpace.local_compact_nhds y _ univ_mem
  have hc := ((P.closed K hk).isCompact.image_of_continuousOn (fun x hx => (P.continuous x hx.1).continuousWithinAt)).isClosed
  refine image_mono inter_subset_left (hc.closure_subset_iff.mpr Subset.rfl ?_)
  apply mem_closure_iff_nhds.mpr
  intro W hW
  obtain ⟨_,⟨hw,hk⟩,x,hx,rfl⟩ := mem_closure_iff_nhds.mp hy _ (inter_mem hW hK)
  exact ⟨f x,hw,x,⟨P.subset hx,show P.g x ∈ K from (P.agrees hx).symm ▸ hk⟩,P.agrees hx⟩

end PartialLimits
end ZilberPink
