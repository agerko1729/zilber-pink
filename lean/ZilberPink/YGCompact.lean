import ZilberPink.YGMeasure
import ZilberPink.YGRegular

/-!
# Compact neighborhoods and differentiability in a planar atlas
-/

namespace ZilberPink.Energy.PlaneAtlas

open Set Filter MeasureTheory Metric
open scoped Topology

variable {Ω : Type*} [TopologicalSpace Ω] (A : PlaneAtlas Ω)

theorem compact_neighborhood (x : Ω) :
    ∃ K : Set Ω, K ∈ 𝓝 x ∧ IsCompact K ∧ K ⊆ (A.chart x).region := by
  let T := A.chart x
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (T.open_domain.mem_nhds (T.project (A.mem x)))
  refine ⟨T.lift '' closedBall (A.proj x) r,?_,(isCompact_closedBall _ _).image T.cont,image_mono hs⟩
  filter_upwards [T.open_image.mem_nhds (A.mem x),A.cont.continuousAt (closedBall_mem_nhds _ hr)] with y hy hz
  exact ⟨A.proj y,hz,T.recover hy⟩

variable {A} [MeasurableSpace Ω] [BorelSpace Ω] [T2Space Ω] {μ : Measure Ω} {B : Set Ω}

omit [T2Space Ω] in
theorem measure_eq_local {i : Ω} (hm : MeasurableSet B) (hi : B ⊆ (A.chart i).region) :
    μ B = A.localMeasure μ i (A.proj '' B) := by
  have he := congrArg (fun ν : Measure ℂ => ν univ) (map_restrict (μ := μ) hm hi)
  simpa only [Measure.map_apply A.cont.measurable MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ] using he

theorem locallyFinite
    (h : ∀ i K, IsCompact K → K ⊆ (A.chart i).domain → A.localMeasure μ i K ≠ ⊤) :
    IsLocallyFiniteMeasure μ := by
  refine ⟨fun x => ?_⟩
  obtain ⟨K,hK,hc,hs⟩ := A.compact_neighborhood x
  refine ⟨K,hK,?_⟩
  rw [measure_eq_local hc.isClosed.measurableSet hs]
  refine lt_top_iff_ne_top.mpr (h x _ (hc.image A.cont) ?_)
  rintro z ⟨y,hy,rfl⟩
  exact (A.chart x).project (hs hy)

theorem EuclideanArea.locallyFinite (h : A.EuclideanArea μ) : IsLocallyFiniteMeasure μ := by
  refine PlaneAtlas.locallyFinite (A := A) fun i K hc hs => ?_
  rw [h i,Measure.restrict_eq_self _ hs]
  exact hc.measure_lt_top.ne

theorem ae_compact (hc : IsCompact B) {P : Ω → Prop}
    (h : ∀ i K, IsCompact K → K ⊆ (A.chart i).region → ∀ᵐ x ∂μ.restrict K, P x) : ∀ᵐ x ∂μ.restrict B, P x := by
  classical
  choose K hk hc' hs using A.compact_neighborhood
  obtain ⟨s,ht⟩ := hc.elim_finite_subcover (fun i => interior (K i)) (fun _ => isOpen_interior)
    (fun x _ => mem_iUnion_of_mem x (mem_interior_iff_mem_nhds.mpr (hk x)))
  have hh : ∀ᵐ x ∂μ, ∀ i ∈ s, x ∈ K i → P x :=
    (Finset.eventually_all s).mpr fun i _ => ae_imp_of_ae_restrict (h i _ (hc' i) (hs i))
  filter_upwards [ae_restrict_mem hc.isClosed.measurableSet,ae_restrict_of_ae hh] with x hx hx'
  obtain ⟨i,hi,hy⟩ := mem_iUnion₂.mp (ht hx)
  exact hx' i hi (interior_subset hy)

theorem Regular.ae_diff {q : Ω → ℝ} (hq : A.Regular q) (h : A.EuclideanArea μ) (hc : IsCompact B) :
    ∀ᵐ x ∂μ.restrict B, A.DiffAt q x := by
  refine ae_compact (A := A) hc fun i K hk hs => ?_
  let T := A.chart i
  have ht : A.proj '' K ⊆ T.domain := by rintro _ ⟨x,hx,rfl⟩; exact T.project (hs hx)
  have hd := (Weak.bounds_on_compact T.open_domain (hq i) (hk.image A.cont) ht).2
  have hm := hk.isClosed.measurableSet
  rw [← h.map_restrict hm hs] at hd
  filter_upwards [ae_restrict_mem hm,ae_of_ae_map A.cont.measurable.aemeasurable hd] with x hx hd'
  exact (diffAt_iff T (hs hx)).mpr hd'

end ZilberPink.Energy.PlaneAtlas
