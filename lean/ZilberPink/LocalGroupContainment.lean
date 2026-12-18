import ZilberPink.GenericContainment
import ZilberPink.SheetDescent

/-!
# Point groups near a local parametrization

All containments use one flat marking. A largest group on a
connected parameter neighborhood contains all nearby point groups
of the parametrized subset, since the parameters of nearby points
can be recovered continuously. For a fixed rational target, testing
containment on a dense subset of the parameters suffices.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
  (V : Variation M r) {S : Set X} {x i : X}

/-- A point group attained densely on a small parameter ball
contains every point group near the center in the subset. -/
theorem exists_generic_local_group (P : M.LocalPlot S x d) (hi : x ∈ V.patch i) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ u ∈ Metric.ball (0 : Vec d) ε,
      (∀ t ∈ Metric.ball 0 ε, P.g t ∈ S ∧ P.g t ∈ V.patch i ∧
        V.markedGroup i (P.g t) ⊆ V.markedGroup i (P.g u)) ∧
      Dense {t : Metric.ball (0 : Vec d) ε | V.markedGroup i (P.g t) = V.markedGroup i (P.g u)} ∧
      M.Near x (fun y => y ∈ S → y ∈ V.patch i ∧ V.markedGroup i y ⊆ V.markedGroup i (P.g u)) := by
  have hx : x ∈ S := P.center ▸ P.lands.self_of_nhds
  obtain ⟨δ, hδ, hp, ha⟩ := V.exists_ball_torusOperator P.plot (P.center.symm ▸ hi)
  obtain ⟨ε, he, hs⟩ := Metric.mem_nhds_iff.mp (P.lands.and (Metric.ball_mem_nhds _ hδ))
  let U := Metric.ball (0 : Vec d) ε
  have hpatch (t) (ht : t ∈ U) : P.g t ∈ V.patch i := hp _ (hs ht).2
  have hb (t) (ht : t ∈ U) : (V.H i (P.g t)).det ≠ 0 := (V.polarized i _ (hpatch t ht)).basis
  have ht : AnalyticTorus V.weight V.label (V.H i ∘ P.g) U :=
    fun z _ k l t h => ha z k l t (hs h).2
  have hd := dense_largest_pointGroup Metric.isOpen_ball (Metric.isConnected_ball he).isPreconnected hb ht
  letI : Nonempty U := ⟨⟨0, Metric.mem_ball_self he⟩⟩
  obtain ⟨u, hu⟩ := hd.nonempty
  refine ⟨ε, he, u, u.property, fun t h => ⟨(hs h).1, hpatch t h, hu t h⟩, ?_, ?_⟩
  · refine hd.mono ?_
    intro t h
    exact Subset.antisymm (hu t t.property) (h u u.property)
  · apply P.near_on_of_eventually hx
    filter_upwards [Metric.ball_mem_nhds (0 : Vec d) he] with t h
    exact ⟨hpatch t h, hu t h⟩

/-- Inclusion maximality on a connected marked parameter neighborhood
is sufficient for a specified point of the plot. -/
theorem near_markedGroup_of_maximal_on_plot (P : M.LocalPlot S x d)
    {U : Set (Vec d)} (ho : IsOpen U) (hc : IsPreconnected U) (h₀ : (0 : Vec d) ∈ U)
    (hf : ∀ t ∈ U, M.Plot (fun v => P.g (t + v))) (hi : ∀ t ∈ U, P.g t ∈ V.patch i)
    {u : Vec d} (hu : u ∈ U)
    (hm : ∀ t ∈ U, V.markedGroup i (P.g u) ⊆ V.markedGroup i (P.g t) →
      V.markedGroup i (P.g t) ⊆ V.markedGroup i (P.g u)) :
    M.Near x (fun y => y ∈ S → y ∈ V.patch i ∧ V.markedGroup i y ⊆ V.markedGroup i (P.g u)) := by
  have hb (t) (ht : t ∈ U) : (V.H i (P.g t)).det ≠ 0 := (V.polarized i _ (hi t ht)).basis
  have ha : AnalyticTorus V.weight V.label (V.H i ∘ P.g) U :=
    fun z _ k l => V.torusOperator_analyticOnNhd hf hi z k l
  letI : Nonempty U := ⟨⟨0, h₀⟩⟩
  obtain ⟨v, hv⟩ := (dense_largest_pointGroup ho hc hb ha).nonempty
  have hle := hm v v.property (hv u hu)
  apply P.near_on_of_eventually (P.center ▸ P.lands.self_of_nhds)
  filter_upwards [ho.mem_nhds h₀] with t ht
  exact ⟨hi t ht, (hv t ht).trans hle⟩

/-- Test a fixed rational target on a dense subset of a parameter
neighborhood. Neither connectedness nor a cover is needed. -/
theorem near_markedGroup_of_dense (P : M.LocalPlot S x d) (hi : x ∈ V.patch i)
    {G : Set (Mat r)} (hG : RationalGroup G) {U : Set (Vec d)} (hU : U ∈ 𝓝 0)
    (hd : Dense {t : U | P.g t ∈ V.patch i ∧ V.markedGroup i (P.g t) ⊆ G}) :
    M.Near x (fun y => y ∈ S → y ∈ V.patch i ∧ V.markedGroup i y ⊆ G) := by
  obtain ⟨ε, he, hp, ha⟩ := V.exists_ball_torusOperator P.plot (P.center.symm ▸ hi)
  obtain ⟨E, hEq⟩ := hG.equations
  apply P.near_on_of_eventually (P.center ▸ P.lands.self_of_nhds)
  filter_upwards [hU, Metric.ball_mem_nhds (0 : Vec d) he] with t ht ht'
  have hb := (V.polarized i _ (hp t ht')).basis
  refine ⟨hp t ht', pointGroup_le _ _ _ hG ?_⟩
  intro A hA
  rw [hEq]
  refine ⟨torus_invertible _ _ _ hb hA, ?_⟩
  rw [hodgeTorus_eq_range _ _ _ hb] at hA
  obtain ⟨z, rfl⟩ := hA
  intro p hpm
  let g := fun v (kl : Fin r × Fin r) => torusOperator V.weight V.label (V.H i (P.g v)) z kl.1 kl.2
  let F := fun v => MvPolynomial.eval₂ (algebraMap ℚ ℂ) (g v) p
  have hf : ContinuousAt F t := by
    have h := AnalyticOnNhd.aeval_mvPolynomial (f := g) (fun kl => ha z kl.1 kl.2) p
    exact (h t ht').continuousAt
  let D := {v : U | P.g v ∈ V.patch i ∧ V.markedGroup i (P.g v) ⊆ G}
  have hs : (F ∘ Subtype.val) '' D ⊆ {0} := by
    rintro _ ⟨v, ⟨hv, hg⟩, rfl⟩
    have hm := hg (torus_le_pointGroup _ _ _
      (torusOperator_mem _ _ _ (V.polarized i _ hv).basis z.property))
    rw [hEq] at hm
    exact hm.2 p hpm
  have hcl := mem_closure_image (hf.comp continuous_subtype_val.continuousAt) (hd ⟨t, ht⟩)
  exact closure_minimal hs isClosed_singleton hcl

/-- At a point of maximal Lie dimension the central point group
itself gives the local bound. -/
theorem near_markedGroup_of_max [IrreducibleSpace X] {W : Subvariety X}
    (P : M.LocalPlot (W : Set X) x d) (hi : x ∈ V.patch i)
    (hm : V.dimPointLie x = V.data.g W) :
    M.Near x (fun y => y ∈ (W : Set X) → y ∈ V.patch i ∧ V.markedGroup i y ⊆ V.markedGroup i x) := by
  apply P.near_on_of_eventually (P.center ▸ P.lands.self_of_nhds)
  simpa only [P.center] using V.eventually_markedGroup_subset P.plot P.lands
    (P.center.symm ▸ hi) (P.center.symm ▸ hm)

/-- With an analytic cover of the subvariety, any of its point groups
containing the nearby groups has maximal Lie dimension and computes
the generic orbit rank at the central flag. -/
theorem ranks_of_near_markedGroup [IrreducibleSpace X] {W : Subvariety X}
    (hc : AnalyticCover M (W : Set X)) (hx : x ∈ (W : Set X)) (hi : x ∈ V.patch i)
    {y : X} (hy : y ∈ (W : Set X)) (hyi : y ∈ V.patch i)
    (hn : M.Near x (fun z => z ∈ (W : Set X) → z ∈ V.patch i ∧
      V.markedGroup i z ⊆ V.markedGroup i y)) :
    V.dimPointLie y = V.data.g W ∧
      Filtered.rank (parabolicSpace V.label (V.H i x)) (V.chartLieSpace hyi) = V.data.a W := by
  obtain ⟨z, hz, hzi, h, _, hg, _, hr⟩ := V.exists_max_group_near hc hx hi hn
  have hle : V.chartLieSpace hzi ≤ V.chartLieSpace hyi := lieSpace_mono _ _ (h hz).2
  have hd : Module.finrank ℂ (V.chartLieSpace hyi) ≤ Module.finrank ℂ (V.chartLieSpace hzi) := by
    rw [← V.chart_finrank hyi, ← V.chart_finrank hzi]
    change V.dimPointLie y ≤ V.dimPointLie z
    rw [hg]
    exact (V.group_isGreatest W).2 ⟨y, hy, rfl⟩
  have he := Submodule.eq_of_le_of_finrank_eq hle (le_antisymm (Submodule.finrank_mono hle) hd)
  refine ⟨?_, he ▸ hr⟩
  change Module.finrank ℂ (V.pointLieSpace y) = _
  rw [V.chart_finrank hyi, ← he, ← V.chart_finrank hzi]
  exact hg

end ZilberPink.Coordinates.Variation
