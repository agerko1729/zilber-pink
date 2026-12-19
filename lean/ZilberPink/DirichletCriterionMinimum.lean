import ZilberPink.DirichletCriterionPatch

/-!
# Local minimality follows from attaining the boundary infimum
-/

namespace ZilberPink.Energy.Dirichlet.Trial

open Matrix Set Filter Hermitian Function MeasureTheory Metric
open scoped Topology Matrix.Norms.Frobenius ComplexOrder
noncomputable section

variable {F Ω : Type*} [Group F] [TopologicalSpace Ω] {r : ℕ}
    {X : FlatCover F Ω} {ρ : F →* Mat r} {D I : Set ℂ} {H : Trial X ρ D} {K : FlatMetric X ρ}
    {G : ℂ → Mat r} {S : Sheet X}

theorem integrable (hc : IsCompact D) (hs : D ⊆ X.base) (hn : volume (frontier D) = 0) (hb : H.Boundary K) :
    IntegrableOn H.baseDensity D := by
  have hp (n : ℕ) : 0 < 1 / ((n:ℝ)+1) := by positivity
  exact (patched_tendsto hc hs hb hn hp tendsto_one_div_add_atTop_nhds_zero_nat).1

namespace Replacement

variable (h : H.Replacement S I G) (hd : RightDeck X)

theorem boundary (hb : H.Boundary K) : (h.trial hd).Boundary K := by
  intro p hp
  have hi : X.z p ∉ interior I := fun hx => hp.2 (h.inside (interior_subset hx))
  exact ((h.off hi).self_of_nhds p rfl).trans (hb p hp)

theorem at_lift {z : ℂ} (hz : z ∈ I) : (h.trial hd).value (S.lift z) = G z := by
  classical
  have hp := S.proj z (h.region hz)
  have hl : S.Label 1 (S.lift z) := ⟨hp.symm ▸ h.region hz,by rw [hp,hd.one]⟩
  change newValue H S I G _ = _
  simp [newValue,hp,hz,S.index_eq hd hl,pull_apply]

theorem density_off {z : ℂ} (hz : z ∉ interior I) : (h.trial hd).baseDensity z = H.baseDensity z := by
  classical
  unfold baseDensity
  split
  · rename_i he
    have hx : X.z he.choose ∉ interior I := he.choose_spec.symm ▸ hz
    have hy : (h.trial hd).localForm he.choose = H.localForm he.choose := if_neg hx
    rw [hy]
  · rfl

theorem integral_eq (K : FlatMetric X ρ) (hc : IsCompact D) (hi : IsCompact I) (hn : volume (frontier I) = 0) :
    (∫ z in I, (h.trial hd).baseDensity z) = ∫ z in I, Hermitian.density G z := by
  apply integral_congr_ae
  filter_upwards [interior_ae hi hn] with z hz
  rw [(h.trial hd).density_sheet S K hc (h.inside (interior_subset hz)) (h.region (interior_subset hz))]
  apply Hermitian.density_congr
  filter_upwards [mem_interior_iff_mem_nhds.mp hz] with y hy
  exact h.at_lift hd hy

include h hd in
theorem compare (hc : IsCompact D) (hs : D ⊆ X.base) (hn : volume (frontier D) = 0)
    (hi : IsCompact I) (hn' : volume (frontier I) = 0) (hb : H.Boundary K)
    (he : H.energy = boundaryEnergy K D) :
    (∫ z in I, Hermitian.density (H.value ∘ S.lift) z) ≤ ∫ z in I, Hermitian.density G z := by
  have hl := collar_le_energy hc hs (h.boundary hd hb) hn
  rw [← boundaryEnergy_eq K hc hs hn,← he] at hl
  have hu := h.inside.trans interior_subset
  have hp := setIntegral_diff hi.isClosed.measurableSet (integrable hc hs hn hb) hu
  have hq := setIntegral_diff hi.isClosed.measurableSet (integrable hc hs hn (h.boundary hd hb)) hu
  have ht : (∫ z in D \ I, (h.trial hd).baseDensity z) = ∫ z in D \ I, H.baseDensity z :=
    setIntegral_congr_fun (hc.isClosed.measurableSet.diff hi.isClosed.measurableSet)
      fun _ hz => h.density_off hd (fun h' => hz.2 (interior_subset h'))
  rw [hq,hp,h.integral_eq hd K hc hi hn'] at ht
  have hh : (∫ z in I, H.baseDensity z) = ∫ z in I, Hermitian.density (H.value ∘ S.lift) z :=
    setIntegral_congr_fun hi.isClosed.measurableSet fun _ hz => H.density_sheet S K hc (h.inside hz) (h.region hz)
  unfold energy at hl
  linarith only [ht,hl,hh]

end Replacement

theorem localMinimum (hd : RightDeck X) (hc : IsCompact D) (hs : D ⊆ X.base) (hn : volume (frontier D) = 0)
    (hb : H.Boundary K) (he : H.energy = boundaryEnergy K D)
    {x : ℂ} (hx : x ∈ interior D) (hy : x ∈ S.region) (hg : MetricGerm G x)
    (ha : G =ᶠ[𝓝 x] H.value ∘ S.lift) : LocalMinimum G x := by
  have hh : ∀ᶠ z in 𝓝 x, z ∈ interior D ∧ z ∈ S.region ∧ MetricGerm G z ∧ G =ᶠ[𝓝 z] H.value ∘ S.lift :=
    (isOpen_interior.eventually_mem hx).and ((S.open_region.eventually_mem hy).and
      (hg.near.and (eventually_eventually_nhds.mpr ha)))
  obtain ⟨R,hR,hr⟩ := nhds_basis_closedBall.mem_iff.mp hh
  let I := closedBall x R
  have hc' : IsCompact I := isCompact_closedBall _ _
  have hn' : volume (frontier I) = 0 := by
    exact measure_mono_null frontier_closedBall_subset_sphere (Measure.addHaar_sphere volume x R)
  refine ⟨I,hc',hn',mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ hR),
    fun z hz => (hr hz).2.2.1,fun A hA hG => ?_⟩
  have h : H.Replacement S I A :=
    ⟨hc'.isClosed,fun _ hz => (hr hz).2.1,fun _ hz => (hr hz).1,hA,
      fun z hz => (hG z hz).trans (hr (hc'.isClosed.frontier_subset hz)).2.2.2⟩
  refine le_trans ?_ (h.compare hd hc hs hn hc' hn' hb he)
  exact (setIntegral_congr_fun hc'.isClosed.measurableSet fun _ hz =>
    Hermitian.density_congr (hr hz).2.2.2).le

end
end ZilberPink.Energy.Dirichlet.Trial
