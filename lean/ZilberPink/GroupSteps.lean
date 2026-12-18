import ZilberPink.GenericContainment

/-!
# Following maximal groups along a connected cover

A step joins points on one ball of plot parameters in one marking.
The source point group lies in the target point group in that
marking. Choosing intermediate points of maximal dimension on
overlaps prevents a loss of group directions at the joins.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r d : ℕ} {M : ProjectiveModel X n} (V : Variation M r)
    {Y : Subvariety X} {i : X} {f : Vec d → X} {U : Set (Vec d)}

/-- Maximal dimension on the larger subvariety gives containment
throughout a connected piece in a single marking. -/
theorem maximal_contains_on_piece (ho : IsOpen U) (hc : IsConnected U)
    (hf : ∀ t ∈ U, M.Plot (fun v => f (t + v))) (hi : ∀ t ∈ U, f t ∈ V.patch i)
    (hy : ∀ t ∈ U, f t ∈ (Y : Set X)) {u : Vec d} (hu : u ∈ U)
    (hm : V.dimPointLie (f u) = V.data.g Y) :
    ∀ t ∈ U, V.markedGroup i (f t) ⊆ V.markedGroup i (f u) := by
  let B := V.H i ∘ f
  have hb (t) (ht : t ∈ U) : (B t).det ≠ 0 := (V.polarized _ _ (hi t ht)).basis
  have ha : AnalyticTorus V.weight V.label B U :=
    fun z _ k l => V.torusOperator_analyticOnNhd hf hi z k l
  letI : Nonempty U := ⟨⟨u, hu⟩⟩
  obtain ⟨v, hv⟩ := (dense_largest_pointGroup ho hc.isPreconnected hb ha).nonempty
  have hL : V.chartLieSpace (hi u hu) ≤ V.chartLieSpace (hi v v.property) :=
    lieSpace_mono _ _ (hv u hu)
  have hd : V.dimPointLie (f v) ≤ V.data.g Y := (V.group_isGreatest Y).2 ⟨f v, hy _ v.property, rfl⟩
  have heq : Module.finrank ℂ (V.chartLieSpace (hi u hu)) =
      Module.finrank ℂ (V.chartLieSpace (hi v v.property)) := by
    apply le_antisymm (Submodule.finrank_mono hL)
    rw [← V.chart_finrank, ← V.chart_finrank]
    exact hd.trans_eq hm.symm
  have he := pointGroup_eq_of_finrank_eq (hb u hu) (hb v v.property) (hv u hu) heq
  exact fun t ht => (hv t ht).trans he.ge

/-- A step in the direction of group inclusion in a single marking. -/
def MarkedStep (Y : Subvariety X) (x y : X) : Prop :=
  ∃ (i : X) (d : ℕ) (f : Vec d → X) (c : Vec d) (ε : ℝ),
    let U := Metric.ball c ε
    (∀ t ∈ U, M.Plot (fun v => f (t + v))) ∧ (∀ t ∈ U, f t ∈ V.patch i ∧ f t ∈ (Y : Set X)) ∧
    x ∈ f '' U ∧ y ∈ f '' U ∧ V.markedGroup i x ⊆ V.markedGroup i y

private theorem steps_on_piece (ho : IsOpen U) (hc : IsConnected U)
    (hf : ∀ t ∈ U, M.Plot (fun v => f (t + v))) (hy : ∀ t ∈ U, f t ∈ (Y : Set X))
    (hd : Dense {v : U | V.dimPointLie (f v) = V.data.g Y})
    (u : U) (hu : V.dimPointLie (f u) = V.data.g Y) (t : U) :
    Relation.ReflTransGen (V.MarkedStep Y) (f t) (f u) := by
  have hall (v : U) : ∃ ε > 0, ∀ t ∈ Metric.ball v.val ε, t ∈ U ∧ f t ∈ V.patch (f v) := by
    have hU : ∀ᶠ t in 𝓝 v.val, t ∈ U := ho.mem_nhds v.property
    exact Metric.mem_nhds_iff.mp (hU.and (V.marking_near_plot (hf v v.property)))
  choose ε hε hs using hall
  let W := fun v : U => {t : U | t.val ∈ Metric.ball v.val (ε v)}
  have hw (v : U) : v ∈ W v := Metric.mem_ball_self (hε v)
  have hop (v : U) : IsOpen (W v) := Metric.isOpen_ball.preimage continuous_subtype_val
  have edge (a b v : U) (ha : a ∈ W v) (hb : b ∈ W v)
      (hm : V.dimPointLie (f b) = V.data.g Y) : V.MarkedStep Y (f a) (f b) := by
    let O := Metric.ball v.val (ε v)
    have hp : ∀ t ∈ O, M.Plot (fun w => f (t + w)) := fun t ht => hf t (hs v t ht).1
    have hi : ∀ t ∈ O, f t ∈ V.patch (f v) := fun t ht => (hs v t ht).2
    have hz : ∀ t ∈ O, f t ∈ (Y : Set X) := fun t ht => hy t (hs v t ht).1
    exact ⟨f v, d, f, v, ε v, hp, fun s h => ⟨hi s h, hz s h⟩, ⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩,
      V.maximal_contains_on_piece Metric.isOpen_ball (Metric.isConnected_ball (hε v))
        hp hi hz hb hm a ha⟩
  letI : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hc.isPreconnected
  let R := fun a b : U => (W a ∩ W b).Nonempty
  have hpath := ConnectedPlotCover.connected_of_open_cover W hop (fun v => ⟨v, hw v⟩)
    (fun v => ⟨v, hw v⟩) R (fun _ _ h => h) u t
  suffices ∀ v, Relation.ReflTransGen R u v → ∀ a ∈ W v,
      Relation.ReflTransGen (V.MarkedStep Y) (f a) (f u) from this t hpath t (hw t)
  intro v hv
  induction hv with
  | refl => exact fun a ha => .single (edge a u u ha (hw u) hu)
  | @tail b c _ hbc ih =>
    obtain ⟨z, hm, hb, hc'⟩ := hd.exists_mem_open ((hop b).inter (hop c)) hbc
    exact fun a ha => (ih z hb).head (edge a z c ha hc' hm)

/-- Propagation inside a connected analytic cover of a subset
controlling both maximal ranks. -/
theorem markedSteps_on_subset {S : Set X} (hs : V.RanksDominated Y S) (h : AnalyticCover M S)
    {x y : X} (hx : x ∈ S) (hy : y ∈ S) (hm : V.dimPointLie y = V.data.g Y) :
    Relation.ReflTransGen (V.MarkedStep Y) x y := by
  obtain ⟨C, hC⟩ := h
  have hr := fun i => V.localRanks_of_connected (hC i).1 (hC i).2.1 (hC i).2.2
  have hd := fun i => (V.ranks_on_subset_charts hs C hr i).2
  have step := fun i => V.steps_on_piece (hC i).1 (hC i).2.1 (hC i).2.2
    (fun _ ht => hs.1 (C.lands i ht)) (hd i)
  obtain ⟨i, u, hu, rfl⟩ := C.covers hy
  obtain ⟨j, t, ht, rfl⟩ := C.covers hx
  suffices ∀ k, Relation.ReflTransGen (fun a b => (C.chart a).overlaps (C.chart b)) i k →
      ∀ v : (C.chart k).U, Relation.ReflTransGen (V.MarkedStep Y) ((C.chart k).f v) ((C.chart i).f u)
    from this j (C.connected i j) ⟨t, ht⟩
  intro k hk
  induction hk with
  | refl => exact step i ⟨u, hu⟩ hm
  | @tail a b _ hab ih =>
    obtain ⟨O, ho, hn, he⟩ := hab
    obtain ⟨v, hv, hvO⟩ := (hd a).exists_mem_open ho hn
    obtain ⟨w, hw, hwv⟩ := he v hvO
    have hmw : V.dimPointLie ((C.chart b).f w) = V.data.g Y := hwv.symm ▸ hv
    have hw' : Relation.ReflTransGen (V.MarkedStep Y) ((C.chart b).f w) ((C.chart i).f u) :=
      hwv.symm ▸ ih v
    exact fun t => (step b ⟨w, hw⟩ hmw t).trans hw'

/-- Every point can reach any point of maximal group dimension
by steps in which transport gives point-group containment. -/
theorem markedSteps_to_maximal (h : AnalyticCover M (Y : Set X)) {x y : X}
    (hx : x ∈ (Y : Set X)) (hy : y ∈ (Y : Set X)) (hm : V.dimPointLie y = V.data.g Y) :
    Relation.ReflTransGen (V.MarkedStep Y) x y :=
  V.markedSteps_on_subset (V.ranksDominated_self Y) h hx hy hm

end ZilberPink.Coordinates.Variation
