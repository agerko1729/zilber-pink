import ZilberPink.MTGenericSection

/-!
# Plot lifts through prescribed points

Outside a proper closed set of the source subvariety,
every plot into the image closure through the image of
a point lifts through that point.
-/

namespace ZilberPink.Coordinates.ProjectiveModel.RegularInCharts

open Filter Set
open scoped Topology

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T] {n m : ℕ}
    {M : ProjectiveModel X n} {N : ProjectiveModel T m} {f : X → T}
    (hf : M.RegularInCharts N f) (Y : Subvariety X)

theorem generic_plot_lifts :
    ∃ E : Set X, IsClosed E ∧ ¬ (Y : Set X) ⊆ E ∧ ∀ y ∈ (Y : Set X), y ∉ E →
      ∀ (d : ℕ) (g : Vec d → T), g 0 = f y → N.Plot g →
      (∀ᶠ t in 𝓝 0, g t ∈ (hf.imageClosure Y : Set T)) →
        ∃ a : Vec d → X, a 0 = y ∧ M.Plot a ∧ (∀ᶠ t in 𝓝 0, a t ∈ (Y : Set X)) ∧ f ∘ a =ᶠ[𝓝 0] g := by
  classical
  obtain ⟨E,hE,hn,h⟩ := hf.generic_chart_section Y
  refine ⟨E,hE,hn,fun y hy hy' d g h₀ hg hl => ?_⟩
  obtain ⟨i,j,q,hi,hj,hq,hq₀,hnear⟩ := h y hy hy'
  rw [← h₀] at hj hq hq₀ hnear
  let P := fun t u => u ∈ (Y : Set X) ∧ M.rep u i ≠ 0 ∧
    M.chart i u = q (N.chart j (g t)) ∧ f u = g t
  have he : ∀ᶠ t in 𝓝 0, ∃ u, P t u :=
    ((hg.eventually_of_near hnear).and hl).mono fun _ h => (h.1 h.2).2
  let a := fun t => if ht : ∃ u, P t u then ht.choose else y
  have ha : ∀ᶠ t in 𝓝 0, P t (a t) := by
    filter_upwards [he] with t ht
    exact (show a t = ht.choose from dif_pos ht).symm ▸ ht.choose_spec
  have ha₀ := ha.self_of_nhds
  refine ⟨a,eq_of_chart_eq ha₀.2.1 hi (ha₀.2.2.1.trans hq₀),⟨i,ha.mono fun _ h => h.2.1,?_⟩,
    ha.mono fun _ h => h.1,ha.mono fun _ h => h.2.2.2⟩
  exact (hq.comp_of_eq (hg.analytic_chart hj) rfl).congr (ha.mono fun _ h => h.2.2.1.symm)

end ZilberPink.Coordinates.ProjectiveModel.RegularInCharts
