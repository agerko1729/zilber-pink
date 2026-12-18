import ZilberPink.ChartSpecialization
import ZilberPink.OrdinaryLimit
import ZilberPink.TupleChartBase

/-!
# Charts of the ordinary arithmetic graph locus

A holomorphic graph through the central tuple factors locally
through the chart of its arithmetic locus if polynomial relations
at the center persist on the graph. A regular base projection
lands in the arithmetic locus of the projected point.
-/

namespace ZilberPink

open Filter Coordinates
open scoped Topology

namespace Specialization.Chart

variable {k d m : ℕ} {x : Vec m} (C : Chart x d)

theorem relations : AlgebraicRelationsPersist C.g := by
  intro f hf
  rw [C.center] at hf
  exact C.lands.mono (fun _ h => h f hf)

theorem factor {σ : Vec k → Vec m} (ha : AnalyticAt ℂ σ 0)
    (h₀ : σ 0 = x) (hp : AlgebraicRelationsPersist σ) :
    ∃ u : Vec k → Vec d, AnalyticAt ℂ u 0 ∧ u 0 = 0 ∧ C.g ∘ u =ᶠ[𝓝 0] σ := by
  let u := fun t => σ t ∘ C.idx - x ∘ C.idx
  have hu : AnalyticAt ℂ u 0 := (analyticAt_pi_iff.mpr fun i =>
    analyticAt_pi_iff.mp ha (C.idx i)).sub analyticAt_const
  have ht : Tendsto σ (𝓝 0) (𝓝 x) := h₀ ▸ ha.continuousAt.tendsto
  refine ⟨u, hu, by simp [u, h₀], ?_⟩
  filter_upwards [hp.simultaneous, ht.eventually C.recover] with t hl hr
  exact hr (h₀ ▸ hl)

end Specialization.Chart

namespace Coordinates.Variation

variable {X : Type} [TopologicalSpace X] {n r m d : ℕ} {M : ProjectiveModel X n}
  (V : Variation M r) {Y : Subvariety X} {x : Vec m}

/-- The chosen base chart and the two maps from ambient frame
coordinates. The first projects to local base parameters. The
second compares the variable frame and the horizontal frame. -/
structure FrameChart (x : Vec m) where
  s : ℕ
  base : Vec s → X
  j : Fin n
  chart : ∀ᶠ v in 𝓝 0, M.rep (base v) j ≠ 0
  analytic : AnalyticAt ℂ (M.chart j ∘ base) 0
  immersed : Function.Injective (fderiv ℂ (M.chart j ∘ base) 0)
  i : X
  mem : base 0 ∈ V.patch i
  S : Vec s → Mat r
  frame : HorizontalFrame V.label (V.H i ∘ base) S
  π : Vec m → Vec s
  π₀ : π x = 0
  projection : AnalyticAt ℂ π x
  θ : Vec m → Mat r
  θ₀ : θ x = 1
  marking : ∀ i j, AnalyticAt ℂ (fun y => θ y i j) x

namespace FrameChart

variable {V} (b : V.FrameChart x) (C : Specialization.Chart x d)

/-- Arithmetic regularity of the projection, expressed in
the fixed projective coordinates of the base. -/
def RegularProjection : Prop :=
  ∀ i, RegularOverAlgebraics C.g (fun t => M.chart b.j (b.base (b.π (C.g t))) i)

theorem lands (hp : b.RegularProjection C) :
    ∀ᶠ t in 𝓝 0, b.base (b.π (C.g t)) ∈ M.arithmeticClosure {b.base 0} := by
  let y := fun t => b.π (C.g t)
  have hz : y 0 = 0 := by simp [y, C.center, b.π₀]
  have ht : Tendsto y (𝓝 0) (𝓝 0) := by
    have h : AnalyticAt ℂ y 0 := b.projection.comp_of_eq C.analytic C.center
    simpa only [hz] using h.continuousAt.tendsto
  have hv : AlgebraicRelationsPersist (fun t => M.chart b.j (b.base (y t))) :=
    C.relations.of_regular hp
  filter_upwards [ht.eventually b.chart, hv.simultaneous] with t hh hm
  apply (M.mem_arithmeticClosure_iff_chart b.chart.self_of_nhds hh).mpr
  change Specialization.Specializes (M.chart b.j (b.base (y 0))) (M.chart b.j (b.base (y t))) at hm
  rwa [hz] at hm

/-- Restrict the marking and the projection to the arithmetic
locus of the graph point. -/
noncomputable def restrict (hp : b.RegularProjection C)
    (he : M.arithmeticClosure {b.base 0} = (Y : Set X)) : V.MarkedGraph Y where
  s := b.s
  t := d
  base := b.base
  j := b.j
  chart := b.chart
  analytic := b.analytic
  immersed := b.immersed
  i := b.i
  mem := b.mem
  S := b.S
  frame := b.frame
  p := b.π ∘ C.g
  center := by simp [C.center, b.π₀]
  holomorphic := b.projection.comp_of_eq C.analytic C.center
  lands := he ▸ b.lands C hp
  Ψ := b.θ ∘ C.g
  identity := by simp [C.center, b.θ₀]
  marking i j := (b.marking i j).comp_of_eq C.analytic C.center

end FrameChart
end Coordinates.Variation
end ZilberPink
