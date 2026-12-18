import ZilberPink.PeriodSource

/-!
# Local analytic equations on a smooth projective model

On a smooth base, finite holomorphic equations along each plot give
finite equations in an affine chart. Apply the plot condition to a
local parametrization and compose its equations with the analytic
map recovering the parameters. The complement is open for the
classical topology.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set Filter
open scoped Topology

variable {X : Type*} [TopologicalSpace X] {n : ℕ} (M : ProjectiveModel X n)

/-- The inverse image along every holomorphic plot is locally the
common zero set of finitely many holomorphic germs. -/
def PlotAnalyticSet (A : Set X) : Prop :=
  ∀ {d : ℕ} {f : Vec d → X}, M.Plot f →
    ∃ F : Finset (Vec d → ℂ), (∀ g ∈ F, AnalyticAt ℂ g 0) ∧
      ∀ᶠ t in 𝓝 (0 : Vec d), (f t ∈ A ↔ ∀ g ∈ F, g t = 0)

/-- Finite local equations in the ambient affine coordinates of a
standard chart at each point. -/
def ChartAnalyticSet (A : Set X) : Prop :=
  ∀ x, ∃ j, M.rep x j ≠ 0 ∧ ∃ F : Finset (Vec n → ℂ),
    (∀ g ∈ F, AnalyticAt ℂ g (M.chart j x)) ∧
      M.Near x (fun y => M.rep y j ≠ 0 ∧ (y ∈ A ↔ ∀ g ∈ F, g (M.chart j y) = 0))

variable {M} {d : ℕ} {x : X} {A : Set X} {P : X → Prop}

theorem Near.self (h : M.Near x P) : P x := by
  obtain ⟨j, hj, U, hU, hp⟩ := h
  exact hp x hj (mem_of_mem_nhds hU)

/-- A classical neighborhood can be read in any standard chart
containing its center. -/
theorem Near.in_chart (h : M.Near x P) {j : Fin n} (hj : M.rep x j ≠ 0) :
    ∃ U ∈ 𝓝 (M.chart j x), ∀ y, M.rep y j ≠ 0 → M.chart j y ∈ U → P y := by
  obtain ⟨l, hl, V, hV, hp⟩ := h
  let q := fun v : Vec n => fun i => v i / v l
  have hq (y : X) (hy : M.rep y j ≠ 0) : q (M.chart j y) = M.chart l y :=
    funext fun i => div_div_div_cancel_right₀ hy _ _
  have hn : M.chart j x l ≠ 0 := div_ne_zero hl hj
  have hc : ContinuousAt q (M.chart j x) :=
    continuousAt_pi.mpr fun i => (continuous_apply i).continuousAt.div
      (continuous_apply l).continuousAt hn
  have ht : Tendsto q (𝓝 (M.chart j x)) (𝓝 (M.chart l x)) := by
    rw [← hq x hj]
    exact hc
  have he : ∀ᶠ v in 𝓝 (M.chart j x), v l ≠ 0 ∧ q v ∈ V :=
    ((continuous_apply l).continuousAt.eventually_ne hn).and (ht.eventually hV)
  refine ⟨_, he, fun y hy hyU => hp y ?_ ?_⟩
  · exact fun hzero => hyU.1 (by simp [chart, hzero])
  · rw [← hq y hy]
    exact hyU.2

/-- The equations on a smooth local plot pull back to the ambient
affine chart by the parameter map. -/
theorem PlotAnalyticSet.local_equations (hA : M.PlotAnalyticSet A)
    (hs : M.SmoothOfDim d) : M.ChartAnalyticSet A := by
  classical
  intro x
  obtain ⟨L⟩ := hs.exists_local_plot x
  obtain ⟨F, ha, he⟩ := hA L.plot
  have hj := (L.recovers.self (Set.mem_univ x)).1
  obtain ⟨U, hU, hr⟩ := L.recovers.in_chart hj
  let G := F.image (fun g => g ∘ L.q)
  refine ⟨L.j, hj, G, ?_, ?_⟩
  · intro g hg
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hg
    exact (ha f hf).comp_of_eq L.analytic L.origin
  · have ht : Tendsto L.q (𝓝 (M.chart L.j x)) (𝓝 0) := by
      simpa only [L.origin] using L.analytic.continuousAt.tendsto
    refine ⟨L.j, hj, _, Filter.inter_mem hU (ht.eventually he), ?_⟩
    intro y hy h
    obtain ⟨_, hy'⟩ := hr y hy h.1 (Set.mem_univ y)
    refine ⟨hy, ?_⟩
    simpa only [Set.mem_setOf_eq, G, Finset.forall_mem_image, Function.comp_apply, hy'] using h.2

/-- Conversely, chart equations restrict to every holomorphic plot,
even without smoothness. -/
theorem ChartAnalyticSet.plot_analytic (hA : M.ChartAnalyticSet A) :
    M.PlotAnalyticSet A := by
  classical
  intro k f hf
  obtain ⟨j, hj, F, ha, he⟩ := hA (f 0)
  let q := M.chart j ∘ f
  refine ⟨F.image (fun g => g ∘ q), ?_, ?_⟩
  · intro g hg
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hg
    exact (ha h hh).comp_of_eq (hf.analytic_chart hj) rfl
  · filter_upwards [hf.eventually_of_near he] with t ht
    simpa only [Finset.forall_mem_image, Function.comp_apply, q] using ht.2

theorem ChartAnalyticSet.near_compl (hA : M.ChartAnalyticSet A) (hx : x ∉ A) :
    M.Near x (· ∉ A) := by
  obtain ⟨j, hj, F, ha, he⟩ := hA x
  rw [he.self.2] at hx
  push Not at hx
  obtain ⟨g, hg, hn⟩ := hx
  obtain ⟨U, hU, h⟩ := he.in_chart hj
  refine ⟨j, hj, _, Filter.inter_mem hU ((ha g hg).continuousAt.eventually_ne hn), ?_⟩
  exact fun y hy hyU hmem => hyU.2 ((h y hy hyU.1).2.mp hmem g hg)

theorem PlotAnalyticSet.near_compl (hA : M.PlotAnalyticSet A) (hs : M.SmoothOfDim d) (hx : x ∉ A) :
    M.Near x (· ∉ A) :=
  (hA.local_equations hs).near_compl hx

end ZilberPink.Coordinates.ProjectiveModel
