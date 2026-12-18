import ZilberPink.PlotEquations

/-!
# Zariski density in every chart of a connected analytic cover

No injectivity condition is imposed on the parametrizations. Directed
overlap suffices to propagate inclusion in a closed algebraic set.
-/

namespace ZilberPink.Coordinates

open Set Filter
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}

namespace ConnectedPlotCover

variable {Y : Set X} (C : ConnectedPlotCover Y)

/-- The regularity of the individual charts in `AnalyticCover`. -/
def Analytic (M : ProjectiveModel X n) : Prop :=
  ∀ i, IsOpen (C.chart i).U ∧ IsConnected (C.chart i).U ∧
    ∀ t ∈ (C.chart i).U, M.Plot (fun v => (C.chart i).f (t + v))

theorem subset_of_patch (ha : C.Analytic M) {A : Set X} (hA : IsClosed A)
    (i : C.index) {O : Set (C.chart i).U} (ho : IsOpen O) (hn : O.Nonempty)
    (h : ∀ t ∈ O, (C.chart i).f t ∈ A) : Y ⊆ A := by
  let good := fun j => MapsTo (C.chart j).f (C.chart j).U A
  have aux (j : C.index) (T : Set (C.chart j).U) (hT : IsOpen T) (ht : T.Nonempty)
      (hs : ∀ t ∈ T, (C.chart j).f t ∈ A) : good j := by
    obtain ⟨x, hx⟩ := ht
    apply M.continue_closed (ha j).2.1.isPreconnected (ha j).2.2 hA x.property
    filter_upwards [((ha j).1.isOpenMap_subtype_val T hT).mem_nhds ⟨x, hx, rfl⟩] with u hu
    obtain ⟨t, ht', rfl⟩ := hu
    exact hs t ht'
  have edge (j k : C.index) (e : (C.chart j).overlaps (C.chart k)) (hk : good k) : good j := by
    obtain ⟨T, hT, ht, hs⟩ := e
    refine aux j T hT ht (fun t htt => ?_)
    obtain ⟨v, hv, he⟩ := hs t htt
    rw [← he]
    exact hk hv
  have path (j k : C.index) : good k → good j := by
    have hp := C.connected j k
    induction hp with
    | refl => exact id
    | tail _ e ih => exact fun hk => ih (edge _ _ e hk)
  intro y hy
  obtain ⟨j, t, ht, rfl⟩ := C.covers hy
  exact path j i (aux i O ho hn h) ht

/-- The complement of a proper algebraic condition is relatively
open and dense in the domain of each chart. -/
theorem dense_avoid (ha : C.Analytic M) {A : Set X} (hA : IsClosed A) (hne : ¬Y ⊆ A)
    (i : C.index) :
    IsOpen {t : (C.chart i).U | (C.chart i).f t ∉ A} ∧
    Dense {t : (C.chart i).U | (C.chart i).f t ∉ A} := by
  constructor
  · apply isOpen_iff_mem_nhds.mpr
    intro t ht
    exact (continuous_subtype_val.tendsto t).eventually (M.avoid_near ((ha i).2.2 _ t.property) hA ht)
  · apply dense_iff_inter_open.mpr
    intro O ho hn
    by_contra h
    apply hne
    apply C.subset_of_patch ha hA i ho hn
    intro t ht
    by_contra! he
    exact h ⟨t, ht, he⟩

end ConnectedPlotCover

/-- Generic group and orbit ranks can be realized simultaneously
outside any one proper algebraic condition. -/
theorem Variation.exists_max_avoiding [IrreducibleSpace X] (V : Variation M r)
    (Y : Subvariety X) (h : AnalyticCover M (Y : Set X)) {A : Set X}
    (hA : IsClosed A) (hne : ¬(Y : Set X) ⊆ A) :
    ∃ x ∈ (Y : Set X), x ∉ A ∧ V.dimPointLie x = V.data.g Y ∧ V.pointOrbitRank x = V.data.a Y := by
  obtain ⟨C, ha⟩ := h
  obtain ⟨y, hy⟩ := Y.isIrreducible.nonempty
  obtain ⟨i, u, hu, _⟩ := C.covers hy
  haveI : Nonempty (C.chart i).U := ⟨⟨u, hu⟩⟩
  obtain ⟨hb, hd⟩ := V.global_ranks_on_charts C
    (fun j => V.localRanks_of_connected (ha j).1 (ha j).2.1 (ha j).2.2) i
  obtain ⟨ho, hd'⟩ := C.dense_avoid ha hA hne i
  obtain ⟨t, hg, ht⟩ := hd.exists_mem_open ho hd'.nonempty
  exact ⟨_, C.lands i t.property, ht, hg, (hb t t.property).2.2 hg⟩

end ZilberPink.Coordinates
