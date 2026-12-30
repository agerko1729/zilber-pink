import ZilberPink.PureVariations.ClassicalBase

/-!
# Holomorphic coordinates on a classical base

The intrinsic neighborhoods and plots are defined in
`ZilberPink.PureVariations.RegularGerms`. Here we characterize
continuity and holomorphy and give local holomorphic coordinates.
-/

namespace ZilberPink.Coordinates.PureVariations.ClassicalBase
open Set Filter
open scoped Topology
noncomputable section
variable (S : ClassicalBase)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

namespace Presentation
variable {S} (P : S.Presentation) {x : S.X}

theorem holomorphicAt_iff (f : S.X → E) (x : S.X) :
    S.HolomorphicAt f x ↔ P.M.GermAnalytic f x := by
  constructor
  · intro h
    obtain ⟨L⟩ := ProjectiveModel.SmoothOfDim.immersedPlot P.obj.smooth.2 x
    exact ProjectiveModel.GermAnalytic.of_plot L.toLocalPlot
      (h _ L.g ((P.plot_iff _).mpr L.plot) L.center)
  rintro h d p hp rfl
  exact h.plot ((P.plot_iff _).mp hp)

theorem holomorphic_iff {T : ClassicalBase} (Q : T.Presentation) (f : S.X → T.X) :
    S.Holomorphic T f ↔ P.M.HolomorphicInCharts Q.M f := by
  constructor
  · intro h x
    obtain ⟨L⟩ := ProjectiveModel.SmoothOfDim.immersedPlot P.obj.smooth.2 x
    obtain ⟨j, hj, ha⟩ := (Q.plot_iff _).mp (h ((P.plot_iff _).mpr L.plot))
    have hn : P.M.Near x (fun y => Q.M.rep (f y) j ≠ 0) := L.toLocalPlot.near_of_eventually hj
    refine ⟨L.j, j, _, (L.recovers.self (mem_univ x)).1,
      ha.comp_of_eq L.analytic L.origin, (hn.and L.recovers).mono ?_⟩
    intro y hy
    exact ⟨hy.1, congrArg (Q.M.chart j ∘ f) (hy.2 (mem_univ y)).2.symm⟩
  exact fun h _ _ hp => (Q.plot_iff _).mpr (h.preservesPlots ((P.plot_iff _).mp hp))

end Presentation

theorem eventually_point_iff (x : S.X) (A : S.Points → Prop) :
    (∀ᶠ y in 𝓝 (S.point x), A y) ↔ ∀ᶠ y in S.neighborhood x, A (S.point y) := by
  let P := S.presentation
  have h := (P.M.eventually_point_iff x (A ∘ P.points.symm)).trans
    (P.near_iff x _)
  constructor
  · intro he
    exact h.mp ((P.points.symm.continuous.tendsto (P.M.point x)).eventually he)
  intro he
  exact (P.points.continuous.tendsto (S.point x)).eventually (h.mpr he)

theorem tendsto_point_iff {Y : Type*} {F : Filter Y} {f : Y → S.X} {x : S.X} :
    Tendsto (S.point ∘ f) F (𝓝 (S.point x)) ↔ Tendsto f F (𝓝 x) ∧
      ∀ (g : S.X → ℂ), Germ.ofFun g ∈ S.O x → Tendsto (g ∘ f) F (𝓝 (g x)) := by
  have h : Tendsto (S.point ∘ f) F (𝓝 (S.point x)) ↔ map f F ≤ S.neighborhood x := by
    constructor
    · intro ht U hu
      exact ht.eventually ((S.eventually_point_iff x (fun y => S.value y ∈ U)).mpr hu)
    intro ht U hu
    exact ht ((S.eventually_point_iff x (· ∈ U)).mp hu)
  rw [h, S.le_neighborhood_iff]
  rfl

/-- Continuity at a single point is equivalent to Zariski
continuity there and continuity of every regular scalar pullback. -/
theorem continuousAt_point_iff {Y : Type*} [TopologicalSpace Y] (f : Y → S.X) (y : Y) :
    ContinuousAt (S.point ∘ f) y ↔ ContinuousAt f y ∧
      ∀ (g : S.X → ℂ), Germ.ofFun g ∈ S.O (f y) → ContinuousAt (g ∘ f) y :=
  S.tendsto_point_iff

theorem Regular.holomorphic {S T : ClassicalBase} {f : S.X → T.X} (hf : S.Regular T f) :
    S.Holomorphic T f :=
  (S.presentation.holomorphic_iff T.presentation f).mpr
    ((S.presentation.regular_iff T.presentation f).mp hf).holomorphicInCharts

end
end ZilberPink.Coordinates.PureVariations.ClassicalBase

/-!
## Intrinsic local holomorphic coordinates

At a smooth point the plots and holomorphic germs can be tested
in any one system of centered local coordinates.
-/

namespace ZilberPink.Coordinates.PureVariations.ClassicalBase
open Set Filter
open scoped Topology
noncomputable section

/-- A local parametrization and its holomorphic inverse, as germs. -/
structure LocalCoordinates (S : ClassicalBase) (x : S.X) (d : ℕ) where
  param : Vec d → S.X
  coord : S.X → Vec d
  plot : S.Plot param
  center : param 0 = x
  holo : S.HolomorphicAt coord x
  origin : coord x = 0
  left : ∀ᶠ y in S.neighborhood x, param (coord y) = y
  right : ∀ᶠ t in 𝓝 0, coord (param t) = t

theorem exists_localCoordinates (S : ClassicalBase) (x : S.X) :
    Nonempty (S.LocalCoordinates x (Order.height (whole S.X)).toNat) := by
  let P := S.presentation
  obtain ⟨L⟩ := ProjectiveModel.SmoothOfDim.immersedPlot P.obj.smooth.2 x
  exact ⟨⟨L.g, L.q ∘ P.M.chart L.j, (P.plot_iff _).mpr L.plot, L.center,
    (P.holomorphicAt_iff _ x).mpr L.toLocalPlot.germAnalytic_parameters, L.origin,
    (P.near_iff x _).mp (L.recovers.mono fun y h => (h (mem_univ y)).2), L.eventually_parameters⟩⟩

variable {S : ClassicalBase} {x : S.X} {d k : ℕ}

theorem Plot.continuousAt_point {p : Vec k → S.X} (h : S.Plot p) :
    ContinuousAt (S.point ∘ p) 0 :=
  (S.continuousAt_point_iff p 0).mpr ⟨h.1, fun g hg => (h.2 g hg).continuousAt⟩

namespace LocalCoordinates
variable (L : S.LocalCoordinates x d)

theorem recovers {p : Vec k → S.X} (hc : ContinuousAt (S.point ∘ p) 0) (hx : p 0 = x) :
    L.param ∘ L.coord ∘ p =ᶠ[𝓝 0] p := by
  have h : ∀ᶠ y in 𝓝 (S.point x), L.param (L.coord (S.value y)) = S.value y :=
    (S.eventually_point_iff _ _).mpr L.left
  rw [← congrArg S.point hx] at h
  exact hc.tendsto.eventually h

theorem plot_iff (p : Vec k → S.X) (hx : p 0 = x) :
    S.Plot p ↔ ContinuousAt (S.point ∘ p) 0 ∧ AnalyticAt ℂ (L.coord ∘ p) 0 := by
  refine ⟨fun h => ⟨h.continuousAt_point, L.holo _ p h hx⟩, ?_⟩
  rintro ⟨hc, ha⟩
  refine ⟨((S.continuousAt_point_iff p 0).mp hc).1, fun g hg => ?_⟩
  have hp := L.plot.2 g (by rwa [L.center, ← hx])
  apply (hp.comp_of_eq ha (by rw [Function.comp_apply, hx, L.origin])).congr
  exact (L.recovers hc hx).mono fun _ h => congrArg g h

theorem holomorphicAt_iff {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : S.X → E) :
    S.HolomorphicAt f x ↔ AnalyticAt ℂ (f ∘ L.param) 0 := by
  refine ⟨fun h => h _ _ L.plot L.center, fun h _ p hp hx => ?_⟩
  obtain ⟨hc, ha⟩ := (L.plot_iff p hx).mp hp
  apply (h.comp_of_eq ha (by rw [Function.comp_apply, hx, L.origin])).congr
  exact (L.recovers hc hx).mono fun _ he => congrArg f he

/-- Changes between centered local coordinates are holomorphic
in both directions and mutually inverse near the origin. -/
theorem transition (K : S.LocalCoordinates x k) :
    AnalyticAt ℂ (K.coord ∘ L.param) 0 ∧
    (L.coord ∘ K.param) ∘ (K.coord ∘ L.param) =ᶠ[𝓝 0] id := by
  refine ⟨K.holo _ _ L.plot L.center, ?_⟩
  filter_upwards [K.recovers L.plot.continuousAt_point L.center, L.right] with t h h'
  exact (congrArg L.coord h).trans h'

end LocalCoordinates
end
end ZilberPink.Coordinates.PureVariations.ClassicalBase
