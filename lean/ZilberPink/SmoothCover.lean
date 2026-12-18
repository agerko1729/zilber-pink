import ZilberPink.CompactCurve
import ZilberPink.FlatFlag

/-!
# Connected analytic covers of smooth bases

At every point a small ball of parameters maps onto a classical
neighborhood. For all nearby centers the corresponding two plot
regions overlap in both directions. The set of centers reachable
by successive overlaps is therefore locally constant. Classical
connectedness makes every center reachable.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set
open scoped Topology

section

variable {X : Type*} [TopologicalSpace X] {n : ℕ}

/-- The base has no partition into two nonempty classical open sets. -/
def ClassicallyConnected (M : ProjectiveModel X n) : Prop :=
  ∀ A : Set X, (∀ x, M.Near x (fun y => y ∈ A ↔ x ∈ A)) → A = ∅ ∨ A = Set.univ

variable {M : ProjectiveModel X n} {x : X} {P Q : X → Prop}

theorem Near.mono (h : M.Near x P) (hPQ : ∀ y, P y → Q y) : M.Near x Q := by
  obtain ⟨j, hj, U, hU, hp⟩ := h
  exact ⟨j, hj, U, hU, fun y hy hyU => hPQ y (hp y hy hyU)⟩

theorem Near.near (h : M.Near x P) : M.Near x (fun y => M.Near y P) := by
  obtain ⟨j, hj, U, hU, hp⟩ := h
  obtain ⟨V, hVU, ho, hxV⟩ := mem_nhds_iff.mp hU
  exact ⟨j, hj, V, ho.mem_nhds hxV, fun y hy hyV =>
    ⟨j, hy, U, Filter.mem_of_superset (ho.mem_nhds hyV) hVU, hp⟩⟩

/-- A directed relation with edges both ways to all nearby points
connects every ordered pair. -/
theorem ClassicallyConnected.paths (hc : M.ClassicallyConnected) (R : X → X → Prop)
    (h : ∀ x, M.Near x (fun y => R x y ∧ R y x)) (u v : X) : Relation.ReflTransGen R u v := by
  let A := {x | Relation.ReflTransGen R u x}
  have hA (x : X) : M.Near x (fun y => y ∈ A ↔ x ∈ A) :=
    (h x).mono fun _ he => ⟨fun hy => Relation.ReflTransGen.tail hy he.2,
      fun hx => Relation.ReflTransGen.tail hx he.1⟩
  have hu : u ∈ A := Relation.ReflTransGen.refl
  rcases hc A hA with he | he
  · simp [he] at hu
  · change v ∈ A
    rw [he]
    exact Set.mem_univ v

end

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n} {x : X}

/-- A plot passing through an interior point of another image has a
nonempty relatively open part landing in that image. -/
private theorem overlaps_of_near {B D : PlotRegion X}
    (hB : ∀ t ∈ B.U, M.Plot (fun v => B.f (t + v)))
    (hx : x ∈ B.f '' B.U) (hD : M.Near x (· ∈ D.f '' D.U)) : B.overlaps D := by
  obtain ⟨t, ht, rfl⟩ := hx
  have hv : ∀ᶠ v in 𝓝 (0 : Vec B.d), B.f (t + v) ∈ D.f '' D.U :=
    (hB t ht).eventually_of_near (P := (· ∈ D.f '' D.U)) (by simpa using hD)
  have hs : Tendsto (fun s => s - t) (𝓝 t) (𝓝 0) := by
    simpa using (continuous_id.sub continuous_const : Continuous (fun s : Vec B.d => s - t)).tendsto t
  have he : ∀ᶠ s in 𝓝 t, B.f s ∈ D.f '' D.U := by
    simpa using hs.eventually hv
  obtain ⟨U, hU, ho, htU⟩ := mem_nhds_iff.mp he
  exact ⟨Subtype.val ⁻¹' U, ho.preimage continuous_subtype_val, ⟨⟨t, ht⟩, htU⟩, fun _ h => hU h⟩

/-- Smoothness and classical connectedness give a connected analytic
cover of the base in any dimension. -/
theorem SmoothOfDim.analyticCover (hs : M.SmoothOfDim d) (hc : M.ClassicallyConnected) :
    AnalyticCover M Set.univ := by
  have aux (x : X) : ∃ B : PlotRegion X, M.Near x (· ∈ B.f '' B.U) ∧ IsOpen B.U ∧
      IsConnected B.U ∧ ∀ t ∈ B.U, M.Plot (fun v => B.f (t + v)) := by
    obtain ⟨L⟩ := hs.exists_local_plot x
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp L.plot.eventually_plot
    let U := Metric.ball (0 : Vec d) ε
    have hn : M.Near x (· ∈ L.g '' U) := by
      apply L.near_of_eventually
      filter_upwards [Metric.ball_mem_nhds (0 : Vec d) hε] with t ht
      exact ⟨t, ht, rfl⟩
    exact ⟨⟨d, L.g, U⟩, hn, Metric.isOpen_ball, Metric.isConnected_ball hε, hb⟩
  choose B hn ha using aux
  let R := fun x y => (B x).overlaps (B y)
  have edge (x : X) : M.Near x (fun y => R x y ∧ R y x) := by
    apply (hn x).near.mono
    intro y hy
    exact ⟨overlaps_of_near (ha x).2.2 hy.self (hn y),
      overlaps_of_near (ha y).2.2 (hn y).self hy⟩
  have hu : (⋃ x, (B x).f '' (B x).U) = Set.univ :=
    Set.eq_univ_of_forall (fun x => Set.mem_iUnion.mpr ⟨x, (hn x).self⟩)
  exact ⟨⟨X, B, hu, hc.paths R edge⟩, ha⟩

/-- On a classically connected smooth projective curve a plot-analytic
set is Zariski closed. -/
theorem PlotAnalyticSet.isClosed_of_projective_curve {A : Set X} (hA : M.PlotAnalyticSet A)
    (hs : M.SmoothOfDim 1) (hc : M.ClassicallyConnected) (hp : M.Projective) :
    IsClosed A :=
  hA.isClosed_of_compact_curve hs (hs.analyticCover hc) hp.classicallyCompact

end ZilberPink.Coordinates.ProjectiveModel
