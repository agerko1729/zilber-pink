import ZilberPink.FrameComparison

/-!
# Recentring a horizontal graph at an arithmetic generic point

A full-dimensional immersed piece inside a subvariety gives generic
centers arbitrarily close to the origin for any holomorphic lift.
For a frame chart at such a center, recovering the original base
plot from the lifted graph implies that its projection is immersed.
The lift itself requires no additional rank hypothesis.
-/

namespace ZilberPink.Coordinates

open Filter Set
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n m r k : ℕ} {M : ProjectiveModel X n}
    {Z : Subvariety X} {base : Vec k → X} {G : Vec k → Vec m} {j : Fin n}

/-- The arithmetic closure of the base point equals the envelope.
All relations of the lifted tuple at the new center persist. -/
theorem ProjectiveModel.StableOverAlgebraics.frequently_generic_immersion [IrreducibleSpace X]
    (hM : M.StableOverAlgebraics) (hfin : Order.height (whole X) < ⊤)
    (hl : ∀ᶠ t in 𝓝 (0 : Vec k), M.rep (base t) j ≠ 0 ∧ base t ∈ (Z : Set X))
    (ha : AnalyticAt ℂ (M.chart j ∘ base) 0) (hi : Function.Injective (fderiv ℂ (M.chart j ∘ base) 0))
    (hd : sdim Z ≤ (k : ℤ)) (hG : AnalyticAt ℂ G 0) :
    ∃ᶠ u in 𝓝 (0 : Vec k), M.rep (base u) j ≠ 0 ∧ (∀ᶠ t in 𝓝 u, base t ∈ (Z : Set X)) ∧
      AnalyticAt ℂ (M.chart j ∘ base) u ∧ Function.Injective (fderiv ℂ (M.chart j ∘ base) u) ∧
      AnalyticAt ℂ G u ∧ M.arithmeticClosure {base u} = (hM.envelope Z : Set X) ∧
      AlgebraicRelationsPersist (fun t => G (u + t)) := by
  have hinj : ∀ᶠ t in 𝓝 (0 : Vec k), Function.Injective (fderiv ℂ (M.chart j ∘ base) t) :=
    ha.fderiv.continuousAt (ContinuousLinearMap.isOpen_injective.mem_nhds hi)
  intro hn
  obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.mp
    (hl.and (ha.eventually_analyticAt.and (hinj.and (hG.eventually_analyticAt.and hn))))
  let U := Metric.ball (0 : Vec k) ε
  have h₀ : (0 : Vec k) ∈ U := Metric.mem_ball_self hε
  haveI : Nonempty U := ⟨⟨0, h₀⟩⟩
  have hZ : base '' U ⊆ (Z : Set X) := by
    rintro _ ⟨t, ht, rfl⟩
    exact (h ht).1.2
  have he := hM.dense_graph_points_of_immersion (G := G) hfin Metric.isOpen_ball
    (Metric.isConnected_ball hε).isPreconnected (fun _ ht => (h ht).1.1)
    (fun _ ht => (h ht).2.1) (fun _ ht => (h ht).2.2.2.1) hZ hd h₀ hi
  obtain ⟨u, hu⟩ := he.nonempty
  obtain ⟨⟨hj, _⟩, ha', hi', hG', hn'⟩ := h u.property
  have hU : ∀ᶠ t in 𝓝 u.val, t ∈ U := Metric.isOpen_ball.mem_nhds u.property
  exact hn' ⟨hj, hU.mono (fun _ ht => (h ht).1.2), ha', hi', hG', hu⟩

namespace Variation.FrameChart

variable {V : Variation M r} {x : Vec m} (b : V.FrameChart x)

/-- A comparison chart centered on the graph. Its projection recovers
the given base plot and its marking is horizontal along the graph. -/
structure LiftAt (base : Vec k → X) (G : Vec k → Vec m) (u : Vec k) : Prop where
  center : G u = x
  projects : ∀ᶠ t in 𝓝 u, b.base (b.π (G t)) = base t
  identity : ∀ᶠ t in 𝓝 u, b.θ (G t) = 1

variable {b} {u : Vec k}

theorem LiftAt.base_center (h : b.LiftAt base G u) : b.base 0 = base u := by
  simpa only [h.center, b.π₀] using h.projects.self_of_nhds

/-- The chart used to check immersion can differ from the chart
of the recentered frame. -/
theorem LiftAt.immersed (h : b.LiftAt base G u) (hG : AnalyticAt ℂ G u)
    (hj : M.rep (base u) j ≠ 0) (hi : Function.Injective (fderiv ℂ (M.chart j ∘ base) u)) :
    Function.Injective (fderiv ℂ (b.π ∘ G) u) := by
  let F := M.chart j ∘ b.base
  let T := b.π ∘ G
  have hT : AnalyticAt ℂ T u := b.projection.comp_of_eq hG h.center
  have hz : T u = 0 := by simp only [T, Function.comp_apply, h.center, b.π₀]
  have hp : M.Plot b.base := ⟨b.j, b.chart, b.analytic⟩
  have hF : AnalyticAt ℂ F (T u) := by
    rw [hz]
    exact hp.analytic_chart (h.base_center.symm ▸ hj)
  have he : F ∘ T =ᶠ[𝓝 u] M.chart j ∘ base := h.projects.mono
    fun _ ht => congrArg (M.chart j) ht
  have hi' : Function.Injective (fderiv ℂ (F ∘ T) u) := by rwa [he.fderiv_eq]
  rw [fderiv_comp u hF.differentiableAt hT.differentiableAt] at hi'
  exact fun _ _ heq => hi' (congrArg (fderiv ℂ F (T u)) heq)

variable {f : Vec (Order.height Z).toNat → X} {H : Vec (Order.height Z).toNat → Vec m}
    {v : Vec (Order.height Z).toNat}

/-- The source map is exactly the recentered horizontal graph. -/
noncomputable def LiftAt.source (h : b.LiftAt f H v) (hH : AnalyticAt ℂ H v)
    (hj : M.rep (f v) j ≠ 0) (hz : ∀ᶠ t in 𝓝 v, f t ∈ (Z : Set X))
    (hi : Function.Injective (fderiv ℂ (M.chart j ∘ f) v))
    (hg : AlgebraicRelationsPersist (fun t => H (v + t))) : b.Source Z := by
  have ht : Tendsto (fun t => v + t) (𝓝 0) (𝓝 v) := by
    simpa only [add_zero] using (continuous_const_add v).tendsto 0
  refine ⟨fun t => H (v + t), hH.comp_of_eq (analyticAt_const.fun_add analyticAt_id) (add_zero v),
    by simpa only [add_zero] using h.center, hg, ht.eventually h.identity, ?_, ?_⟩
  · filter_upwards [ht.eventually h.projects, ht.eventually hz] with t he hzt
    rwa [he]
  · change Function.Injective (fderiv ℂ (fun t => (b.π ∘ H) (v + t)) 0)
    rw [fderiv_comp_add_left, add_zero]
    exact h.immersed hH hj hi

/-- Extra hypotheses on the frame charts may be retained when
choosing the arithmetic generic center. -/
theorem exists_source_of_lift [IrreducibleSpace X] (hM : M.StableOverAlgebraics)
    (hfin : Order.height (whole X) < ⊤)
    (hl : ∀ᶠ t in 𝓝 0, M.rep (f t) j ≠ 0 ∧ f t ∈ (Z : Set X))
    (ha : AnalyticAt ℂ (M.chart j ∘ f) 0) (hi : Function.Injective (fderiv ℂ (M.chart j ∘ f) 0))
    (hH : AnalyticAt ℂ H 0) {P : ∀ u, V.FrameChart (H u) → Prop}
    (hL : ∀ᶠ u in 𝓝 0, ∃ b : V.FrameChart (H u), b.LiftAt f H u ∧ P u b) :
    ∃ u, ∃ b : V.FrameChart (H u), P u b ∧ M.arithmeticClosure {b.base 0} = (hM.envelope Z : Set X) ∧
      ∃ s : b.Source Z, s.σ = fun t => H (u + t) := by
  have hh := hM.frequently_generic_immersion hfin hl ha hi le_rfl hH
  obtain ⟨u, ⟨hj, hz, _, hi', hH', he, hg⟩, b, hb, hP⟩ := (hh.and_eventually hL).exists
  exact ⟨u, b, hP, hb.base_center.symm ▸ he, hb.source hH' hj hz hi' hg, rfl⟩

end Variation.FrameChart
end ZilberPink.Coordinates
