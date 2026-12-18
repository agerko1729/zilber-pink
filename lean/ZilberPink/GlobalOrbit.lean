import ZilberPink.AnalyticCover
import ZilberPink.OrbitPropagation

/-!
# Maximal orbit rank detects maximal group dimension

A largest point group exists on each small connected plot in one
marking. Its filtered rank is constant there. At a point of maximal
orbit rank, propagation bounds every point group on the plot by the
group at that point. The dense group maxima on a connected analytic
cover then give the global converse to the rank comparison.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Module Set
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
  (V : Variation M r) {U : Set (Vec d)} {f : Vec d → X} {i : X}

theorem grade_analyticOnNhd (hf : ∀ t ∈ U, M.Plot (fun v => f (t + v)))
    (hi : ∀ t ∈ U, f t ∈ V.patch i) (j k : Fin r) :
    AnalyticOnNhd ℝ (fun t => grade V.weight V.label (V.H i (f t)) j k) U := by
  intro t ht
  have h := V.grade_analyticAt (i := i) (hf t ht) (by simpa using hi t ht) j k
  have hu : AnalyticAt ℝ (fun y : Vec d => y - t) t := analyticAt_id.sub analyticAt_const
  simpa [Function.comp_def] using h.comp_of_eq hu (sub_self t)

/-- In one marking, a point maximizing orbit rank has a group
containing all the other point groups of the connected plot. -/
theorem pointGroup_le_of_max_orbit (ho : IsOpen U) (hc : IsPreconnected U)
    (hf : ∀ t ∈ U, M.Plot (fun v => f (t + v))) (hi : ∀ t ∈ U, f t ∈ V.patch i)
    {x y : Vec d} (hx : x ∈ U)
    (hm : ∀ t ∈ U, V.pointOrbitRank (f t) ≤ V.pointOrbitRank (f x)) (hy : y ∈ U) :
    pointGroup V.weight V.label (V.H i (f y)) ⊆ pointGroup V.weight V.label (V.H i (f x)) := by
  let D := V.H i ∘ f
  have hp (t : Vec d) (ht : t ∈ U) : Polarized V.weight V.label (V.Q i) (D t) :=
    V.polarized i _ (hi t ht)
  have hb (t : Vec d) (ht : t ∈ U) := (hp t ht).basis
  have ha : AnalyticTorus V.weight V.label D U :=
    fun z _ j k => V.torusOperator_analyticOnNhd hf hi z j k
  have ht : ContinuousTorus V.weight V.label D U := fun z hz j k => (ha z hz j k).continuousOn
  letI : Nonempty U := ⟨⟨x, hx⟩⟩
  obtain ⟨u, hu⟩ := (dense_largest_pointGroup ho hc hb ha).nonempty
  let G := pointGroup V.weight V.label (D u)
  have hG : RationalGroup G := rational_pointGroup _ _ _ (hb u u.property)
  have hT (t : Vec d) (h : t ∈ U) : hodgeTorus V.weight V.label (D t) ⊆ G :=
    (torus_le_pointGroup _ _ _).trans (hu t h)
  have he : Filtered.rank (parabolicSpace V.label (D x)) (V.chartLieSpace (hi x hx)) =
      Filtered.rank (parabolicSpace V.label (D x)) (lieSpace hG) := by
    have hh : V.chartLieSpace (hi x hx) ≤ lieSpace hG := lieSpace_mono _ hG (hu x hx)
    apply le_antisymm (Filtered.rank_mono (parabolicSpace V.label (D x)) hh)
    calc
      _ = Filtered.rank (parabolicSpace V.label (D u)) (lieSpace hG) :=
        orbit_constant hc ht hb hG hT hx u.property
      _ = V.pointOrbitRank (f u) := (V.chart_orbitRank (hi u u.property)).symm
      _ ≤ V.pointOrbitRank (f x) := hm u u.property
      _ = _ := V.chart_orbitRank (hi x hx)
  have hd (t : Vec d) (h : t ∈ U) (j k : Fin r) :
      DifferentiableAt ℝ (fun z => grade V.weight V.label (D z) j k) t :=
    (V.grade_analyticOnNhd hf hi j k t h).differentiableAt
  exact group_le_of_equal_orbit (D := D) ho hc hp hd hG hu hx he hy

variable [IrreducibleSpace X] {Y Z : Subvariety X}

/-- A point of maximal orbit rank attains the global maximum of
the group dimension on an analytically covered subvariety. -/
theorem group_of_max_orbit (hc : AnalyticCover M (Y : Set X)) {x : X} (hx : x ∈ (Y : Set X))
    (he : V.pointOrbitRank x = V.data.a Y) : V.dimPointLie x = V.data.g Y := by
  obtain ⟨C, ha⟩ := hc
  obtain ⟨j, t, ht, rfl⟩ := C.covers hx
  obtain ⟨hbound, hdense⟩ := V.global_ranks_on_charts C
    (fun k => V.localRanks_of_connected (ha k).1 (ha k).2.1 (ha k).2.2) j
  apply le_antisymm (hbound t ht).1
  let f := (C.chart j).f
  have h : ∀ᶠ s in 𝓝 t, s ∈ (C.chart j).U ∧ f s ∈ V.patch (f t) :=
    Filter.inter_mem ((ha j).1.mem_nhds ht) (V.marking_near_plot ((ha j).2.2 t ht))
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp h
  let U := Metric.ball t ε
  have htU : t ∈ U := Metric.mem_ball_self hε
  have hi (s) (hs : s ∈ U) : f s ∈ V.patch (f t) := (hb hs).2
  have hf (s) (hs : s ∈ U) : M.Plot (fun v => f (s + v)) := (ha j).2.2 s (hb hs).1
  have hm (s) (hs : s ∈ U) : V.pointOrbitRank (f s) ≤ V.pointOrbitRank (f t) :=
    (hbound s (hb hs).1).2.1.trans he.ge
  have ho : IsOpen {s : (C.chart j).U | s.val ∈ U} :=
    Metric.isOpen_ball.preimage continuous_subtype_val
  obtain ⟨s, hs, hsU⟩ := hdense.exists_mem_open ho ⟨⟨t, ht⟩, htU⟩
  have hsub := V.pointGroup_le_of_max_orbit Metric.isOpen_ball
    (Metric.isConnected_ball hε).isPreconnected hf hi htU hm hsU
  have hL : V.chartLieSpace (hi s hsU) ≤ V.chartLieSpace (hi t htU) := lieSpace_mono _ _ hsub
  rw [← hs]
  change finrank ℂ (V.pointLieSpace (f s)) ≤ finrank ℂ (V.pointLieSpace (f t))
  rw [V.chart_finrank (hi s hsU), V.chart_finrank (hi t htU)]
  exact Submodule.finrank_mono hL

/-- Only the larger subvariety needs an analytic cover. -/
theorem group_eq_of_domain_eq (hc : AnalyticCover M (Y : Set X)) (hZY : Z ≤ Y)
    (he : V.data.a Z = V.data.a Y) : V.data.g Z = V.data.g Y := by
  apply le_antisymm (V.group_mono hZY)
  obtain ⟨x, hx, h⟩ := (V.domain_isGreatest Z).1
  exact (V.group_isGreatest Z).2 ⟨x, hx, V.group_of_max_orbit hc (hZY hx) (h.trans he)⟩

theorem domain_eq_iff_group_eq (hc : AnalyticCover M (Y : Set X)) (hZY : Z ≤ Y) :
    V.data.a Z = V.data.a Y ↔ V.data.g Z = V.data.g Y :=
  ⟨V.group_eq_of_domain_eq hc hZY, V.domain_eq_of_analyticCover hc hZY⟩

/-- Enlarging a special subvariety strictly increases orbit dimension. -/
theorem domain_lt_of_special (hc : AnalyticCover M (Y : Set X)) (hZ : Z ∈ V.data.special)
    (hZY : Z < Y) : V.data.a Z < V.data.a Y :=
  lt_of_le_of_ne (V.domain_mono hZY.le) (fun he => hZ Y hZY (V.group_eq_of_domain_eq hc hZY.le he).symm)

end ZilberPink.Coordinates.Variation
