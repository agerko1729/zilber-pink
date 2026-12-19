import ZilberPink.CrossingRun
import ZilberPink.CrossingPeriod
import ZilberPink.DivisorGeometryBoundary

/-!
# Limits at coordinate boundaries

Any cluster value in the generic domain quotient is a
genuine limit. Points on coordinate hyperplanes that
still belong to the base obey the same limit.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter PuncturedCube ProjectiveModel ComplexGerms
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {U : Set X} [IrreducibleSpace U] {ho : IsOpen U} (V : Variation (M.restrictOpen ho) r)
    (hs : (M.restrictOpen ho).Smooth) {z : U} {Γ : Subgroup (RationalChange r)}
    (hΓ : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel hs z Γ)

theorem continuousAt_openPeriods {x : X} (hx : x ∈ U) :
    ContinuousAt (V.openPeriods hs hΓ) (M.point x) :=
  (V.continuous_hodgePeriodMap hΓ hs).continuousAt.comp (M.continuousAt_openValue ho hx)

include hl in
theorem exists_limit_of_cluster_boundary {w : U} {Λ : Subgroup (RationalChange r)}
    (hΛ : V.monodromyGroup w ≤ Λ) (hl' : V.DomainLevel hs w Λ) (h : M.CoordinateBoundary U) {x : X}
    {b : DomainQuotient Γ (V.hodgeDomain z)}
    (hb : MapClusterPt b (𝓝[M.value ⁻¹' U] (M.point x)) (V.openPeriods hs hΓ)) :
    ∃ b', Tendsto (V.openPeriods hs hΛ) (𝓝[M.value ⁻¹' U] (M.point x)) (𝓝 b') := by
  let N := M.restrictOpen ho
  by_cases hx : x ∈ U
  · exact ⟨_,(V.continuousAt_openPeriods hs hΛ hx).continuousWithinAt⟩
  obtain ⟨d,g,hg,hplot,hu,hcov⟩ := h.parameters hx (W := univ) (M.near_of_forall x fun _ => mem_univ _)
  let f := openValue U ∘ g
  let P := V.hodgePeriodMap hΓ hs ∘ N.point ∘ f
  have ha : PuncturedCube.Holomorphic N f := by
    intro t ht
    have ht' : t ∈ Metric.ball 0 1 := mem_ball_zero_iff.mpr ((pi_norm_lt_iff zero_lt_one).mpr fun i => (ht i).2)
    exact (hplot t ht').openValue (by simpa only [add_zero] using (hu ht).1)
  have hc : ∀ᶠ t in 𝓝 0, g t ∈ U → ContinuousAt (N.point ∘ f) t := by
    filter_upwards [Metric.ball_mem_nhds _ zero_lt_one] with t ht hu
    have hsub : ContinuousAt (fun s => s-t) t := continuousAt_id.sub continuousAt_const
    have hh : ContinuousAt (M.point ∘ g) t := by
      simpa only [Function.comp_def,add_sub_cancel] using (hplot t ht).continuousAt_point.comp_of_eq hsub (sub_self t)
    exact (M.continuousAt_openValue ho hu).comp_of_eq hh rfl
  have hcluster : MapClusterPt b (𝓝[region d] 0) P := by
    apply mapClusterPt_iff_frequently.mpr
    intro S hS hn
    obtain ⟨O,hsub,ho',hO⟩ := mem_nhds_iff.mp hS
    have hu : ∀ᶠ t in generic 0, P t ∉ O := by
      filter_upwards [generic_region,(eventually_nhdsWithin_iff.mp hn).filter_mono generic_le_nhds] with t ht he hm
      exact he ht (hsub hm)
    have hnear : ∀ᶠ t in 𝓝 0, g t ∈ U → P t ∉ O := by
      filter_upwards [eventually_generic_near hu,hc] with t ht hh hu
      have he : ContinuousAt P t := (V.continuous_hodgePeriodMap hΓ hs).continuousAt.comp (hh hu)
      exact ho'.isClosed_compl.mem_of_tendsto (he.tendsto.mono_left generic_le_nhds) ht
    apply mapClusterPt_iff_frequently.mp hb O (ho'.mem_nhds hO)
    exact eventually_nhdsWithin_iff.mpr ((M.eventually_point_iff x _).mpr (hcov _ hnear))
  have ht := V.finiteTurns_of_cluster_hodgePeriod ha hΓ hs hl hcluster
  obtain ⟨p,hp⟩ := V.period_limit_of_finiteTurns hs hΛ hl' ha ht (A := g ⁻¹' U) hc
  refine ⟨p,fun S hS => eventually_nhdsWithin_iff.mpr ((M.eventually_point_iff x _).mpr ?_)⟩
  exact hcov _ (eventually_nhdsWithin_iff.mp (hp.eventually hS))

include hl in
theorem tendsto_of_cluster_boundary (h : M.CoordinateBoundary U) {x : X}
    {b : DomainQuotient Γ (V.hodgeDomain z)}
    (hb : MapClusterPt b (𝓝[M.value ⁻¹' U] (M.point x)) (V.openPeriods hs hΓ)) :
    Tendsto (V.openPeriods hs hΓ) (𝓝[M.value ⁻¹' U] (M.point x)) (𝓝 b) := by
  letI := V.t2Space_domain hs hΓ hl
  obtain ⟨y,hy⟩ := V.exists_limit_of_cluster_boundary hs hΓ hl hΓ hl h hb
  have he : b = y := eq_of_nhds_neBot (ClusterPt.mono hb hy).neBot
  exact he.symm ▸ hy

include hl in
theorem cluster_iff_boundary [IrreducibleSpace X] {w : U} {Λ : Subgroup (RationalChange r)}
    (hΛ : V.monodromyGroup w ≤ Λ) (hl' : V.DomainLevel hs w Λ) (h : M.CoordinateBoundary U) (x : M.Points) :
    (∃ b, MapClusterPt b (𝓝[M.value ⁻¹' U] x) (V.openPeriods hs hΓ)) ↔
      ∃ b, MapClusterPt b (𝓝[M.value ⁻¹' U] x) (V.openPeriods hs hΛ) := by
  have hd := HorizontalExtension.dense_points M ho (nonempty_coe_sort.mp inferInstance)
  haveI := mem_closure_iff_nhdsWithin_neBot.mp (hd x)
  constructor
  · rintro ⟨_,hb⟩
    obtain ⟨y,hy⟩ := V.exists_limit_of_cluster_boundary hs hΓ hl hΛ hl' h (x := M.value x) hb
    rw [M.point_value] at hy
    exact ⟨y,hy.mapClusterPt⟩
  rintro ⟨_,hb⟩
  obtain ⟨y,hy⟩ := V.exists_limit_of_cluster_boundary hs hΛ hl' hΓ hl h (x := M.value x) hb
  rw [M.point_value] at hy
  exact ⟨y,hy.mapClusterPt⟩

include hl in
theorem exists_partialPeriodExtension [IrreducibleSpace X] (h : M.CoordinateBoundary U) :
    Nonempty (V.PartialPeriodExtension hs hΓ) := by
  letI := V.t2Space_domain hs hΓ hl
  letI := V.locallyCompactSpace_domain hs hΓ hl
  have hd := HorizontalExtension.dense_points M ho (nonempty_coe_sort.mp inferInstance)
  have hc : ContinuousOn (V.openPeriods hs hΓ) (M.value ⁻¹' U) := fun _ hx =>
    (V.continuousAt_openPeriods hs hΓ hx).continuousWithinAt
  obtain ⟨P⟩ := PartialLimits.of_cluster hd hc (fun x _ h' => V.tendsto_of_cluster_boundary hs hΓ hl h (x := M.value x) h')
  exact ⟨⟨P⟩⟩

end ZilberPink.Coordinates.Variation
