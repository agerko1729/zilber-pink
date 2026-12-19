import ZilberPink.AnalyticCritical
import ZilberPink.ProjectedSheets
import ZilberPink.ZariskiDensity
import ZilberPink.PlotEquations
import ZilberPink.CompactCurve
import Mathlib.Analysis.Convex.PathConnected

/-!
# Local paths avoiding an algebraic subset

In a classical neighborhood on a smooth base, all nearby
points of a nonempty Zariski open lie in one path component
of its intersection with the neighborhood.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set Filter Metric
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n : ℕ} (M : ProjectiveModel X n) {U P : Set X} {x : X}

theorem exists_in_open_near (ho : IsOpen U) (hn : U.Nonempty) {Q : X → Prop}
    (hq : M.Near x Q) : ∃ y ∈ U, Q y := by
  have h : ¬ ((whole X) : Set X) ⊆ Uᶜ := by
    obtain ⟨y, hy⟩ := hn
    exact fun h => h (mem_univ y) hy
  have hx : M.point x ∈ closure (M.value ⁻¹' (((whole X) : Set X) \ Uᶜ)) := by
    rw [M.closure_diff ho.isClosed_compl h]
    exact mem_univ x
  obtain ⟨t, ht, hh⟩ := ((mem_closure_iff_frequently.mp hx).and_eventually
    ((M.eventually_point_iff x (fun t => Q (M.value t))).mpr hq)).exists
  exact ⟨M.value t, not_not.mp ht.2, hh⟩

theorem exists_local_paths_in_open (hs : M.Smooth) (ho : IsOpen U) (hn : U.Nonempty)
    (hp : M.Near x (· ∈ P)) :
    ∃ W : Set X, M.Near x (· ∈ W) ∧ W ⊆ P ∧
      ∀ y ∈ W ∩ U, ∀ z ∈ W ∩ U, JoinedIn (M.value ⁻¹' (P ∩ U)) (M.point y) (M.point z) := by
  obtain ⟨A⟩ := hs.2.exists_local_plot x
  obtain ⟨L, hL, _, h₀, F, hF, he⟩ := M.plot_equations (x := 0) (f := A.g)
    (by simpa only [zero_add] using A.plot) ho.isClosed_compl
  have hplot := A.plot.eventually_plot
  have ht := A.plot.eventually_of_near (A.center.symm ▸ hp)
  obtain ⟨ε, hε, hB⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (hL.mem_nhds h₀) (hplot.and ht))
  let B := ball (0 : Vec (Order.height (whole X)).toNat) ε
  have hBL : B ⊆ L := fun _ h => (hB h).1
  have hh : ContinuousOn (M.point ∘ A.g) B := continuousOn_point_of_plots (fun _ h => (hB h).2.1)
  let W := A.g '' B
  have hw : M.Near x (· ∈ W) := A.near_of_eventually
    (Filter.mem_of_superset (ball_mem_nhds _ hε) (fun _ h => ⟨_, h, rfl⟩))
  have hwp : W ⊆ P := by
    rintro _ ⟨t, ht, rfl⟩
    exact (hB ht).2.2
  refine ⟨W, hw, hwp, ?_⟩
  let E := {t ∈ B | ∀ g : F, g.val t = 0}
  have heq (t) (ht : t ∈ B) : t ∈ E ↔ A.g t ∉ U := by
    simpa only [E, mem_setOf_eq, ht, true_and, Subtype.forall, mem_compl_iff] using (he t (hBL ht)).symm
  obtain ⟨_, hu, b, hb, rfl⟩ := M.exists_in_open_near ho hn hw
  have hnot : b ∉ E := fun h => (heq b hb).mp h hu
  have ha (g : F) : AnalyticOnNhd ℂ g.val B := (hF _ g.property).mono hBL
  have hi : interior E = ∅ := by
    apply not_nonempty_iff_eq_empty.mp
    rintro ⟨u, hu⟩
    apply hnot
    refine ⟨hb, fun g => ?_⟩
    have hz : g.val =ᶠ[𝓝 u] 0 := Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp hu)
      (fun t ht => ht.2 g)
    exact (ha g).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball _ _).isPreconnected (interior_subset hu).1 hz hb
  obtain ⟨D, hD, hsub⟩ := (analytic_zero_parametrizations (U := B) isOpen_ball ha).exists_thin_boundary
  change E \ interior E ⊆ D at hsub
  rw [hi, diff_empty] at hsub
  have hopen : IsOpen (B \ E) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro t ⟨ht, hn⟩
    have hu : A.g t ∈ U := not_not.mp ((heq t ht).not.mp hn)
    have hv := (hh.continuousAt (isOpen_ball.mem_nhds ht)) ((ho.preimage M.continuous_value).mem_nhds hu)
    filter_upwards [isOpen_ball.mem_nhds ht, hv] with t ht hu
    exact ⟨ht, fun h => (heq t ht).mp h hu⟩
  have hc := hopen.isConnected_iff_isPathConnected.mp
    ⟨⟨b, hb, hnot⟩, hD.isPreconnected_diff hsub hopen (convex_ball _ _)⟩
  rintro _ ⟨⟨s, hs, rfl⟩, hu⟩ _ ⟨⟨t, ht, rfl⟩, hv⟩
  have h := (hc.joinedIn s ⟨hs, fun h => (heq s hs).mp h hu⟩ t ⟨ht, fun h => (heq t ht).mp h hv⟩)
  apply (h.map_continuousOn (hh.mono diff_subset)).mono
  rintro _ ⟨a, ⟨ha, hn⟩, rfl⟩
  exact ⟨hwp ⟨a, ha, rfl⟩, not_not.mp ((heq a ha).not.mp hn)⟩

end ZilberPink.Coordinates.ProjectiveModel
