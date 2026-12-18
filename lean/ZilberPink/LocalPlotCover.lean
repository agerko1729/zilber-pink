import ZilberPink.ComplexPoints

/-!
# Connected analytic covers from local parametrizations

On a classically preconnected subset, a local plot at each point
supplies a connected analytic cover. The dimension of the parameter
ball may depend on the point. Its image contains a relatively open
neighborhood of the center, which suffices to establish overlaps.
-/

namespace ZilberPink.Coordinates

open Filter Set
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n} {Y : Set X}

/-- Relative neighborhoods inside the plot images connect the
parameter balls by directed overlaps. -/
theorem analyticCover_of_localPlots (hc : IsPreconnected (M.value ⁻¹' Y))
    (hP : ∀ x ∈ Y, ∃ d, Nonempty (M.LocalPlot Y x d)) : AnalyticCover M Y := by
  let S := M.value ⁻¹' Y
  haveI : PreconnectedSpace S := Subtype.preconnectedSpace hc
  have aux (x : S) : ∃ (B : PlotRegion X) (U : Set M.Points),
      IsOpen U ∧ x.val ∈ U ∧ (∀ z ∈ U, M.value z ∈ Y → M.value z ∈ B.f '' B.U) ∧
      (∀ t ∈ B.U, B.f t ∈ Y) ∧ IsOpen B.U ∧ IsConnected B.U ∧
      ∀ t ∈ B.U, M.Plot (fun v => B.f (t + v)) := by
    obtain ⟨d, ⟨L⟩⟩ := hP (M.value x.val) x.property
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp (L.lands.and L.plot.eventually_plot)
    let D := Metric.ball (0 : Vec d) ε
    have hn : M.Near (M.value x.val) (fun y => y ∈ Y → y ∈ L.g '' D) := by
      apply L.near_on_of_eventually x.property
      filter_upwards [Metric.ball_mem_nhds (0 : Vec d) hε] with t ht
      exact ⟨t, ht, rfl⟩
    have he : ∀ᶠ z in 𝓝 x.val, M.value z ∈ Y → M.value z ∈ L.g '' D :=
      (M.eventually_point_iff (M.value x.val) _).mpr hn
    obtain ⟨U, hU, ho, hx⟩ := mem_nhds_iff.mp he
    exact ⟨⟨d, L.g, D⟩, U, ho, hx, fun _ hz => hU hz, fun _ ht => (hb ht).1,
      Metric.isOpen_ball, Metric.isConnected_ball hε, fun _ ht => (hb ht).2⟩
  choose B U ho hx hsub hlands ha using aux
  have hu : (⋃ i, (B i).f '' (B i).U) = Y := by
    ext y
    rw [mem_iUnion]
    constructor
    · rintro ⟨i, t, ht, rfl⟩
      exact hlands i t ht
    · intro hy
      let i : S := ⟨M.point y, hy⟩
      exact ⟨i, hsub i i.val (hx i) hy⟩
  let W (i : S) : Set S := Subtype.val ⁻¹' U i
  have edge (i j : S) (h : (W i ∩ W j).Nonempty) : (B i).overlaps (B j) := by
    obtain ⟨x, hi, hj⟩ := h
    obtain ⟨t, ht, he⟩ := hsub i x.val hi x.property
    let f : (B i).U → M.Points := fun u => M.point ((B i).f u.val)
    have hf : Continuous f :=
      (ProjectiveModel.continuousOn_point_of_plots (ha i).2.2).restrict
    refine ⟨f ⁻¹' U j, (ho j).preimage hf, ⟨⟨t, ht⟩, ?_⟩, ?_⟩
    · change M.point ((B i).f t) ∈ U j
      rw [he, M.point_value]
      exact hj
    · exact fun u hv => hsub j (f u) hv (hlands i u.val u.property)
  exact ⟨⟨S, B, hu, ConnectedPlotCover.connected_of_open_cover W
    (fun i => (ho i).preimage continuous_subtype_val) (fun i => ⟨i, hx i⟩)
    (fun i => ⟨i, hx i⟩) _ edge⟩, ha⟩

end ZilberPink.Coordinates
