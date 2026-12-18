import ZilberPink.PrimeChartOpen
import ZilberPink.PrimeChartPlot
import ZilberPink.ProjectiveDimension

/-!
# Full-dimensional plots on a dense Zariski open

A chain through a projective subvariety gives a lower bound on
the coheight of one affine chart prime. Elimination realizes at
least that many independent parameters off a proper closed
subset. Slicing at projected levels gives the reverse inequality.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n : ℕ} (M : ProjectiveModel X n) (Z : Subvariety X)

/-- On a nonempty relatively Zariski-open subset, the nearby
subvariety admits holomorphic coordinates of its algebraic
dimension, with injective derivative and a local inverse. -/
theorem generic_immersedPlot :
    ∃ D : Set X, IsClosed D ∧ ¬ (Z : Set X) ⊆ D ∧
      ∀ x ∈ (Z : Set X), x ∉ D → Nonempty (M.ImmersedPlot Z x (Order.height Z).toNat) := by
  obtain ⟨j, h, hh⟩ := M.exists_chartPrime_height Z
  obtain ⟨d, q, hb, hq, hc⟩ := PrimeChart.exists_chart_coheight (M.chartPrime j Z h)
  let D := {x | M.rep x j ≠ 0 → MvPolynomial.eval (M.chart j x) q = 0}
  have hn : ¬ (Z : Set X) ⊆ D := fun hd => hq ((M.mem_chartPrime j Z h q).mpr hd)
  have he : ∀ x ∈ (Z : Set X), x ∉ D → Nonempty (M.ImmersedPlot Z x d) := by
    intro x hx hxD
    have hj : M.rep x j ≠ 0 := fun hf => hxD fun hm => (hm hf).elim
    have hne : MvPolynomial.eval (M.chart j x) q ≠ 0 := fun hf => hxD fun _ => hf
    obtain ⟨c⟩ := hc _ (M.affinePiece_subset j Z h ⟨x, hx, hj, rfl⟩) hne
    exact M.immersedPlot_of_chart hj c
  have hd : (Order.height Z).toNat ≤ d := ENat.toNat_le_of_le_coe (hh.trans hb)
  obtain ⟨x, hx, hn'⟩ := Set.not_subset.mp hn
  obtain ⟨c⟩ := he x hx hn'
  have hb' := M.immersion_dim_le (M.height_lt_top (whole X)) c.lands c.chart
    (c.plot.analytic_chart c.chart.self_of_nhds) c.immersed
  change (d : ℤ) ≤ (Order.height Z).toNat at hb'
  have eq : d = (Order.height Z).toNat := by omega
  rw [eq] at he
  exact ⟨D, M.isClosed_chart_equation j q, hn, he⟩

/-- No assumptions on smoothness or field of definition. -/
theorem exists_immersedPlot :
    ∃ x ∈ (Z : Set X), Nonempty (M.ImmersedPlot Z x (Order.height Z).toNat) := by
  obtain ⟨D, _, hD, hp⟩ := M.generic_immersedPlot Z
  obtain ⟨x, hx, hn⟩ := Set.not_subset.mp hD
  exact ⟨x, hx, hp x hx hn⟩

end ZilberPink.Coordinates.ProjectiveModel
