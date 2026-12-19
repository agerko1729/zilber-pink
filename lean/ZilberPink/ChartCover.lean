import ZilberPink.SpreadCharts
import Mathlib.Topology.Covering.Basic

/-!
# Coordinate projections with no points at infinity

Use a compact ambient graph to bound the fibers of a local
homeomorphism and show its restriction is a covering map.
-/

namespace ZilberPink.Coordinates

open Set Filter Topology Function
open scoped Topology

theorem covering_of_closed_graph {X Y K L : Type}
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]
    [TopologicalSpace K] [CompactSpace K] [TopologicalSpace L] [T2Space L]
    {f : X → Y} {i : X → K} {j : Y → L} {p : K → L} (hf : IsLocalHomeomorph f)
    (hi : IsEmbedding i) (hj : Continuous j) (hin : Injective j) (hp : Continuous p)
    (eq : ∀ t, p (i t) = j (f t)) {S : Set K} (hc : IsClosed S)
    (hr : range i = S ∩ p ⁻¹' range j) :
    IsCoveringMap f ∧ ∀ y, (f ⁻¹' {y}).Finite := by
  have hs : range i ⊆ S := hr.subset.trans inter_subset_left
  have hcl : IsClosedMap f := by
    intro A hA
    have he : f '' A = j ⁻¹' (p '' closure (i '' A)) := by
      ext y
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact ⟨i x,subset_closure (mem_image_of_mem _ hx),eq x⟩
      rintro ⟨t,ht,he⟩
      have hS : t ∈ S := closure_minimal ((image_subset_range _ _).trans hs) hc ht
      obtain ⟨x,rfl⟩ := hr.symm.subset ⟨hS,⟨y,he.symm⟩⟩
      have hx : x ∈ closure A := by rwa [hi.isInducing.closure_eq_preimage_closure_image]
      exact ⟨x,hA.closure_subset hx,hin ((eq x).symm.trans he)⟩
    rw [he]
    exact (hp.isClosedMap _ isClosed_closure).preimage hj
  have he (x : X) : ∃ e : OpenPartialHomeomorph X Y, x ∈ e.source ∧ e = f := by
    obtain ⟨e,hx,h⟩ := hf x
    exact ⟨e,hx,h.symm⟩
  have ht (y : Y) : (f ⁻¹' {y}).Finite := by
    have hh : i '' (f ⁻¹' {y}) = S ∩ p ⁻¹' {j y} := by
      ext z
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact ⟨hs (mem_range_self x),(eq x).trans (congrArg j hx)⟩
      rintro ⟨hz,hw⟩
      obtain ⟨x,rfl⟩ := hr.symm.subset ⟨hz,⟨y,hw.symm⟩⟩
      exact ⟨x,hin ((eq _).symm.trans hw),rfl⟩
    have hc' : IsCompact (f ⁻¹' {y}) := by
      rw [hi.isInducing.isCompact_iff,hh]
      exact (hc.inter (isClosed_singleton.preimage hp)).isCompact
    exact hc'.finite (.of_openPartialHomeomorph f subset_rfl (fun x _ => he x))
  exact ⟨fun y => hcl.isEvenlyCovered_of_openPartialHomeomorph (ht y) (fun x _ => he x),ht⟩

namespace ProjectiveModel

variable {X : Type} [TopologicalSpace X] {n d : ℕ} (M : ProjectiveModel X n)
    (j : Fin n) (q : Fin d → Fin n)

noncomputable def project (x : X) : Vec d := M.chart j x ∘ q

theorem project_continuousAt {x : X} (hj : M.rep x j ≠ 0) :
    ContinuousAt (M.project j q ∘ M.value) (M.point x) :=
  (Segre.analyticAt_restrict q _).continuousAt.comp_of_eq (M.continuousAt_chart hj) rfl

theorem project_nhds {x : X} (h : M.HasSectionAt x j q) :
    Filter.map (M.project j q ∘ M.value) (𝓝 (M.point x)) = 𝓝 (M.project j q x) := by
  refine le_antisymm (M.project_continuousAt j q h.1) ?_
  intro V hV
  obtain ⟨hj,s,hsa,hs,hr⟩ := h
  obtain ⟨B,hB,hsub⟩ := ((M.eventually_point_iff x (fun t => M.project j q (M.value t) ∈ V)).mp hV).in_chart hj
  rw [← hr.self.2] at hB
  filter_upwards [hs,hsa.continuousAt hB] with t h h'
  obtain ⟨u,hu,he⟩ := h.2
  have hh := hsub u hu (he.symm ▸ h')
  change M.chart j u ∘ q ∈ V at hh
  rwa [he,h.1] at hh

theorem project_localHomeomorph (h : ∀ x, M.HasSectionAt x j q) :
    IsLocalHomeomorph (M.project j q ∘ M.value) := by
  let f := M.project j q ∘ M.value
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => M.project_continuousAt j q (h _).1
  have ho : IsOpenMap f := by
    intro U hU
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨x,hx,rfl⟩
    change f '' U ∈ 𝓝 (M.project j q (M.value x))
    rw [← M.project_nhds j q (h (M.value x))]
    change f ⁻¹' (f '' U) ∈ 𝓝 x
    exact mem_of_superset (hU.mem_nhds hx) (subset_preimage_image _ _)
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro x
  obtain ⟨_,s,_,_,hr⟩ := h (M.value x)
  let V := {y | M.rep (M.value y) j ≠ 0 ∧ s (f y) = M.chart j (M.value y)}
  have hh : V ∈ 𝓝 x := (M.eventually_point_iff (M.value x) _).mpr hr
  obtain ⟨U,hU,hu,hx⟩ := mem_nhds_iff.mp hh
  refine ⟨U,hu.mem_nhds hx,isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    ⟨hc.comp continuous_subtype_val,?_,ho.comp hu.isOpenMap_subtype_val⟩⟩
  intro y z he
  have hy := hU y.property
  have hz := hU z.property
  exact Subtype.ext (congrArg M.point (M.eq_of_chart_eq hy.1 hz.1 (hy.2.symm.trans ((congrArg s he).trans hz.2))))

end ProjectiveModel
end ZilberPink.Coordinates
