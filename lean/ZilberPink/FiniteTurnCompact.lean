import ZilberPink.FiniteTurnOpen
import ZilberPink.DivisorGeometryFinite

/-!
# Compact period closure characterizes finite boundary charts
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter ProjectiveModel PuncturedCube
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {U : Set X} [IrreducibleSpace U] {ho : IsOpen U} (V : Variation (M.restrictOpen ho) r)
    (hs : (M.restrictOpen ho).Smooth) {z : U} {Γ : Subgroup (RationalChange r)}
    (hΓ : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel hs z Γ)

namespace PartialPeriodExtension

variable {V hs hΓ} (E : V.PartialPeriodExtension hs hΓ)

include hl in
theorem eq_univ_iff_compact (hk : M.ClassicallyCompact) :
    E.B = univ ↔ IsCompact (closure (V.domainPeriodImage hΓ (V.hodgeDomain z) (whole U))) := by
  letI := M.compactSpace_points_iff.mpr hk
  rw [E.image_closure_eq hl hk]
  constructor
  · intro h
    have hc : IsCompact E.B := by rw [h]; exact isCompact_univ
    exact hc.image_of_continuousOn (fun x hx => (E.continuous x hx).continuousWithinAt)
  intro h
  have he : E.B ∩ E.g ⁻¹' (E.g '' E.B) = E.B := inter_eq_left.mpr (subset_preimage_image _ _)
  have hb := E.closed _ h
  rw [he] at hb
  have hd := HorizontalExtension.dense_points M ho (nonempty_coe_sort.mp inferInstance)
  exact eq_univ_of_forall fun x => closure_minimal E.subset hb (hd x)

include hl in
omit [IrreducibleSpace X] in
theorem eq_univ_iff_finiteBoundaryCharts (hb : M.CoordinateBoundary U) : E.B = univ ↔ V.FiniteBoundaryCharts := by
  constructor
  · intro he x hx
    obtain ⟨d,g,hg,hplot,hlands,hcov⟩ := hb.parameters hx (W := univ) (M.near_of_forall x fun _ => mem_univ _)
    have ha : Holomorphic (M.restrictOpen ho) (openValue U ∘ g) := by
      intro t ht
      have ht' : t ∈ Metric.ball 0 1 := mem_ball_zero_iff.mpr ((pi_norm_lt_iff zero_lt_one).mpr fun i => (ht i).2)
      exact (hplot t ht').openValue (by simpa only [add_zero] using (hlands ht).1)
    have hz : M.Plot g := by simpa only [zero_add] using hplot 0 (Metric.mem_ball_self zero_lt_one)
    have hm : MapsTo g (region d) U := fun _ ht => (hlands ht).1
    exact ⟨d,g,hg,hz,hm,hcov,ha,(E.mem_iff_finiteTurns hl hm ha hz.continuousAt_point).mp (he.ge (mem_univ _))⟩
  intro h
  apply eq_univ_of_forall
  intro x
  by_cases hx : M.value x ∈ U
  · exact E.subset hx
  obtain ⟨d,g,hg,hp,hu,_,ha,ht⟩ := h (M.value x) hx
  have hmem := (E.mem_iff_finiteTurns hl hu ha hp.continuousAt_point).mpr ht
  simpa only [hg,M.point_value] using hmem

end PartialPeriodExtension

include hs hl in
theorem compact_closure_iff_finiteBoundaryCharts (hk : M.ClassicallyCompact) (hb : M.CoordinateBoundary U) :
    IsCompact (closure (V.domainPeriodImage hΓ (V.hodgeDomain z) (whole U))) ↔ V.FiniteBoundaryCharts := by
  obtain ⟨E⟩ := V.exists_partialPeriodExtension hs hΓ hl hb
  exact (E.eq_univ_iff_compact hl hk).symm.trans (E.eq_univ_iff_finiteBoundaryCharts hl hb)

end ZilberPink.Coordinates.Variation
