import ZilberPink.HodgeLocus
import ZilberPink.Separation

/-!
# Isolation on a Zariski open neighborhood (§9.2)

This implication uses algebraicity of the transported loci. The
isolated point can be chosen in any open piece of a plot in the
connected cover. Neither uncountable avoidance nor algebraicity
of arbitrary period fibers is assumed.
-/

namespace ZilberPink.Coordinates.Variation

open Set Module Filter
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
  {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r) {Z : Subvariety X}

/-- Inside this marking, the inverse image of the orbit, hence also
the period fiber, lies in Z off a closed set missing x. -/
def Isolated (Z : Subvariety X) (i x : X) : Prop :=
  x ∈ (Z : Set X) ∧ x ∈ V.patch i ∧
  V.dimPointLie x = V.data.g Z ∧ V.pointOrbitRank x = V.data.a Z ∧
  ∃ A : Set X, IsClosed A ∧ x ∉ A ∧ V.flagOrbit i x ⊆ (Z : Set X) ∪ A

theorem isolate_on_plot (hs : Z ∈ V.data.special) (hV : V.ClosedTransported)
    (C : ConnectedPlotCover (Z : Set X)) (ha : C.Analytic M) (j : C.index)
    {T : Set (Vec (C.chart j).d)} (ho : IsOpen T) (hc : IsConnected T)
    (hsub : T ⊆ (C.chart j).U) {i : X} (hi : ∀ t ∈ T, (C.chart j).f t ∈ V.patch i) :
    ∃ t ∈ T, V.Isolated Z i ((C.chart j).f t) := by
  let f := (C.chart j).f
  have hb (t) (ht : t ∈ T) : (V.H i (f t)).det ≠ 0 := (V.polarized i (f t) (hi t ht)).basis
  have htor : AnalyticTorus V.weight V.label (V.H i ∘ f) T := fun z _ k l =>
    V.torusOperator_analyticOnNhd (fun t ht => (ha j).2.2 t (hsub ht)) hi z k l
  letI : Nonempty T := hc.nonempty.to_subtype
  obtain ⟨u, hu⟩ := (dense_largest_pointGroup ho hc.isPreconnected hb htor).nonempty
  let G := V.markedGroup i (f u)
  have hG : RationalGroup G := V.markedGroup_rational (hi u u.property)
  have hr : finrank ℂ (lieSpace hG) ≤ V.data.g Z := by
    have he := V.chart_finrank (hi u u.property)
    exact he.symm.le.trans ((V.group_isGreatest Z).2 ⟨_, C.lands j (hsub u.property), rfl⟩)
  obtain ⟨A, hA, hn, hh⟩ := V.separate_closed hs (hV i (f u) (hi u u.property))
    (fun _ hx => (V.transported_rank hG hx).trans hr)
  obtain ⟨hoa, hda⟩ := C.dense_avoid ha hA hn j
  let S : Set (C.chart j).U := Subtype.val ⁻¹' T
  have hS : IsOpen S := ho.preimage continuous_subtype_val
  have hnon : S.Nonempty := ⟨⟨u, hsub u.property⟩, u.property⟩
  obtain ⟨v, hv, hvS⟩ := hda.exists_mem_open hS hnon
  obtain ⟨hmax, hd⟩ := V.global_ranks_on_charts C
    (fun k => V.localRanks_of_connected (ha k).1 (ha k).2.1 (ha k).2.2) j
  obtain ⟨t, hg, ht, htA⟩ := hd.exists_mem_open (hS.inter hoa) ⟨v, hvS, hv⟩
  refine ⟨t, ht, C.lands j t.property, hi t ht, hg, (hmax t t.property).2.2 hg,
    A, hA, htA, ?_⟩
  intro y hy
  obtain ⟨k, hk, e, he, hiso, heq⟩ := V.orbit_le_transported (hi t ht) hy
  exact hh ⟨k, hk, e, he, hiso, fun _ hx => hu t ht (heq hx)⟩

/-- The orbit and fiber containment hold densely on each parametrization. -/
theorem dense_isolated (hs : Z ∈ V.data.special) (hV : V.ClosedTransported)
    (C : ConnectedPlotCover (Z : Set X)) (ha : C.Analytic M) (j : C.index) :
    Dense {t : (C.chart j).U | ∃ i, V.Isolated Z i ((C.chart j).f t)} := by
  apply dense_iff_inter_open.mpr
  rintro O ho ⟨t, ht⟩
  have h₁ : ∀ᶠ v in 𝓝 (t : Vec (C.chart j).d), v ∈ Subtype.val '' O :=
    ((ha j).1.isOpenMap_subtype_val O ho).mem_nhds ⟨t, ht, rfl⟩
  have h₂ := V.marking_near_plot ((ha j).2.2 t t.property)
  obtain ⟨ε, he, hb⟩ := Metric.mem_nhds_iff.mp (h₁.and h₂)
  have hsub : Metric.ball (t : Vec (C.chart j).d) ε ⊆ (C.chart j).U := by
    intro u hu
    obtain ⟨v, _, rfl⟩ := (hb hu).1
    exact v.property
  obtain ⟨v, hv, hiso⟩ := V.isolate_on_plot hs hV C ha j Metric.isOpen_ball
    (Metric.isConnected_ball he) hsub (fun _ hu => (hb hu).2)
  obtain ⟨w, hw, rfl⟩ := (hb hv).1
  exact ⟨w, hw, _, hiso⟩

end ZilberPink.Coordinates.Variation
