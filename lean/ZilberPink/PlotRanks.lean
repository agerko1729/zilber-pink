import ZilberPink.Generic
import ZilberPink.SplitAnalytic
import ZilberPink.OrbitConstancy
import ZilberPink.ChartGluing

/-!
# Both generic ranks on analytic plots

A simultaneous maximum exists densely on a connected parameter patch
in a single marking. Moreover, wherever the group dimension is
maximal the orbit dimension is maximal too. The argument uses the
negative adjoint weights of the Hodge torus.
-/

namespace ZilberPink.Coordinates.Variation

open Set Module

variable {X : Type} [TopologicalSpace X] {n d r : ℕ} {M : ProjectiveModel X n}
  (V : Variation M r) {U : Set (Vec d)} {f : Vec d → X} {i : X}

theorem localRanks_of_analyticTorus (ho : IsOpen U) (hc : IsConnected U)
    (hi : ∀ t ∈ U, f t ∈ V.patch i) (ha : AnalyticTorus V.weight V.label (V.H i ∘ f) U) :
    LocalRanks V f U := by
  letI : Nonempty U := hc.nonempty.to_subtype
  let H := V.H i ∘ f
  have hb : ∀ t ∈ U, (H t).det ≠ 0 := fun t ht => (V.polarized i (f t) (hi t ht)).basis
  have ht : ContinuousTorus V.weight V.label H U := fun z hz k l => (ha z hz k l).continuousOn
  have hd := dense_largest_pointGroup ho hc.isPreconnected hb ha
  obtain ⟨v, hv⟩ := hd.nonempty
  let G := pointGroup V.weight V.label (H v)
  have hG : RationalGroup G := rational_pointGroup _ _ _ (hb v v.property)
  let L := lieSpace hG
  have hT (x) (hx : x ∈ U) : hodgeTorus V.weight V.label (H x) ⊆ G :=
    (torus_le_pointGroup _ _ _).trans (hv x hx)
  have hle (x) (hx : x ∈ U) : V.chartLieSpace (hi x hx) ≤ L :=
    lieSpace_mono _ _ (hv x hx)
  refine ⟨finrank ℂ L, Filtered.rank (parabolicSpace V.label (H v)) L, ?_, ?_⟩
  · intro x hx
    have he := orbit_constant hc.isPreconnected ht hb hG hT hx v.property
    have hg : V.dimPointLie (f x) = finrank ℂ (V.chartLieSpace (hi x hx)) :=
      V.chart_finrank (hi x hx)
    have hr := V.chart_orbitRank (hi x hx)
    refine ⟨hg.le.trans (Submodule.finrank_mono (hle x hx)), ?_, fun hm => ?_⟩
    · exact hr.le.trans ((Filtered.rank_mono _ (hle x hx)).trans he.le)
    · have heq := Submodule.eq_of_le_of_finrank_eq (hle x hx) (hg.symm.trans hm)
      rw [hr, heq]
      exact he
  · refine hd.mono ?_
    intro x hx
    have hback : L ≤ V.chartLieSpace (hi x x.property) := lieSpace_mono _ _ (hx v v.property)
    have he := le_antisymm (hle x x.property) hback
    change finrank ℂ (V.pointLieSpace (f x)) = _
    rw [V.chart_finrank (hi x x.property), he]

theorem localRanks_of_plots (ho : IsOpen U) (hc : IsConnected U)
    (hi : ∀ t ∈ U, f t ∈ V.patch i) (hf : ∀ t ∈ U, M.Plot (fun v => f (t + v))) :
    LocalRanks V f U :=
  V.localRanks_of_analyticTorus ho hc hi (fun z _ k l => V.torusOperator_analyticOnNhd hf hi z k l)

theorem exists_ball_localRanks (hf : M.Plot f) :
    ∃ ε : ℝ, 0 < ε ∧ LocalRanks V f (Metric.ball 0 ε) := by
  obtain ⟨ε, he, hp, ha⟩ := V.exists_ball_torusOperator hf (V.covers (f 0))
  refine ⟨ε, he, V.localRanks_of_analyticTorus Metric.isOpen_ball ?_ hp
    (fun z _ k l => ha z k l)⟩
  exact Metric.isConnected_ball he

end ZilberPink.Coordinates.Variation
