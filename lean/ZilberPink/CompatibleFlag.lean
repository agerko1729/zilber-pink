import ZilberPink.HodgeLocus
import ZilberPink.Realization

/-!
# A common flag for generic Lie algebras

On a connected marked open part of an analytic chart, a largest
point group has the global group dimension. Its orbit rank remains
equal to the global orbit dimension at every flag on that part of
the chart. This realizes the two ranks for nested subvarieties at
a single point of the smaller one.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Module Set
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
  {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r)
  {Z Y : Subvariety X} {i x : X}

/-- The largest group on a connected marked open set realizes both
global ranks, with the orbit rank computed at any flag in the set. -/
theorem exists_largest_on_marked_chart (C : ConnectedPlotCover (Y : Set X))
    (ha : C.Analytic M) (j : C.index) {U : Set (Vec (C.chart j).d)}
    (ho : IsOpen U) (hc : IsConnected U) (hsub : U ⊆ (C.chart j).U)
    (hi : ∀ t ∈ U, (C.chart j).f t ∈ V.patch i) :
    ∃ u, ∃ hu : u ∈ U, finrank ℂ (V.chartLieSpace (hi u hu)) = V.data.g Y ∧
      ∀ t ∈ U, V.markedGroup i ((C.chart j).f t) ⊆ V.markedGroup i ((C.chart j).f u) ∧
        Filtered.rank (parabolicSpace V.label (V.H i ((C.chart j).f t)))
          (V.chartLieSpace (hi u hu)) = V.data.a Y := by
  let f := (C.chart j).f
  let D := V.H i ∘ f
  have hb (t) (ht : t ∈ U) : (D t).det ≠ 0 := (V.polarized i _ (hi t ht)).basis
  have htor : AnalyticTorus V.weight V.label D U := fun z _ k l =>
    V.torusOperator_analyticOnNhd (fun t ht => (ha j).2.2 t (hsub ht)) hi z k l
  letI : Nonempty U := hc.nonempty.to_subtype
  obtain ⟨u, hu⟩ := (dense_largest_pointGroup ho hc.isPreconnected hb htor).nonempty
  obtain ⟨hbound, hdense⟩ := V.global_ranks_on_charts C
    (fun k => V.localRanks_of_connected (ha k).1 (ha k).2.1 (ha k).2.2) j
  have hO : IsOpen {s : (C.chart j).U | s.val ∈ U} := ho.preimage continuous_subtype_val
  obtain ⟨s, hs, hsU⟩ := hdense.exists_mem_open hO ⟨⟨u, hsub u.property⟩, u.property⟩
  have hle : V.chartLieSpace (hi s hsU) ≤ V.chartLieSpace (hi u u.property) := lieSpace_mono _ _ (hu s hsU)
  have hg : V.dimPointLie (f u) = V.data.g Y := by
    apply le_antisymm (hbound u (hsub u.property)).1
    rw [← hs]
    change finrank ℂ (V.pointLieSpace (f s)) ≤ finrank ℂ (V.pointLieSpace (f u))
    rw [V.chart_finrank (hi s hsU), V.chart_finrank (hi u u.property)]
    exact Submodule.finrank_mono hle
  refine ⟨u, u.property, (V.chart_finrank (hi u u.property)).symm.trans hg, fun t ht => ⟨hu t ht, ?_⟩⟩
  have hG := V.markedGroup_rational (hi u u.property)
  have hT (v) (hv : v ∈ U) : hodgeTorus V.weight V.label (D v) ⊆ V.markedGroup i (f u) :=
    (torus_le_pointGroup _ _ _).trans (hu v hv)
  have hcont : ContinuousTorus V.weight V.label D U := fun z hz k l => (htor z hz k l).continuousOn
  calc
    _ = Filtered.rank (parabolicSpace V.label (D u)) (lieSpace hG) :=
      orbit_constant hc.isPreconnected hcont hb hG hT ht u.property
    _ = V.pointOrbitRank (f u) := (V.chart_orbitRank (hi u u.property)).symm
    _ = V.data.a Y := (hbound u (hsub u.property)).2.2 hg

/-- In any marking at any point of the subvariety, a point group
of maximal dimension contains the given point group and realizes
the generic orbit rank at the given flag. -/
theorem exists_max_group_at_flag (hc : AnalyticCover M (Y : Set X))
    (hx : x ∈ (Y : Set X)) (hi : x ∈ V.patch i) :
    ∃ y ∈ (Y : Set X), ∃ hy : y ∈ V.patch i, V.markedGroup i x ⊆ V.markedGroup i y ∧
      finrank ℂ (V.chartLieSpace hy) = V.data.g Y ∧
      Filtered.rank (parabolicSpace V.label (V.H i x)) (V.chartLieSpace hy) = V.data.a Y := by
  obtain ⟨C, ha⟩ := hc
  obtain ⟨j, t, ht, rfl⟩ := C.covers hx
  let f := (C.chart j).f
  have hp : ∀ᶠ v in 𝓝 (0 : Vec (C.chart j).d), f (t + v) ∈ V.patch i :=
    ((ha j).2.2 t ht).eventually_of_near (P := fun y => y ∈ V.patch i)
      (by simpa using V.openPatch i _ hi)
  have hshift : Tendsto (fun v => v - t) (𝓝 t) (𝓝 0) := by
    simpa using (continuous_id.sub continuous_const :
      Continuous (fun v : Vec (C.chart j).d => v - t)).tendsto t
  have hp' : ∀ᶠ v in 𝓝 t, f v ∈ V.patch i := by simpa using hshift.eventually hp
  obtain ⟨ε, he, hball⟩ := Metric.mem_nhds_iff.mp (hp'.and ((ha j).1.mem_nhds ht))
  obtain ⟨u, hu, hg, hr⟩ := V.exists_largest_on_marked_chart C ha j Metric.isOpen_ball
    (Metric.isConnected_ball he) (fun _ h => (hball h).2) (fun _ h => (hball h).1)
  obtain ⟨hle, ha'⟩ := hr t (Metric.mem_ball_self he)
  exact ⟨f u, C.lands j (hball hu).2, (hball hu).1, hle, hg, ha'⟩

/-- Compute the two pairs of generic ranks at a maximizing point
of the smaller subvariety using its Hodge flag. -/
theorem compatibleRanks_of_analyticCover (hZ : AnalyticCover M (Z : Set X))
    (hY : AnalyticCover M (Y : Set X)) (hle : Z ≤ Y) : CompatibleRanks V Z Y := by
  obtain ⟨x, hx, hg⟩ := (V.group_isGreatest Z).1
  have ha := V.orbit_of_max_group (V.rankCover_of_analytic hZ) hx hg
  obtain ⟨y, _, hy, hxy, hg', ha'⟩ := V.exists_max_group_at_flag hY (hle hx) (V.covers x)
  exact ⟨parabolicSpace V.label (V.H x x), V.pointLieSpace x, V.chartLieSpace hy,
    lieSpace_mono _ _ hxy, hg, hg', ha, ha'⟩

end ZilberPink.Coordinates.Variation
