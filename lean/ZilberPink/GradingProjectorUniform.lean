import ZilberPink.GradingProjectorOptima

/-!
# Uniform approximation of every point orbit rank by a Lie space with bounded projector denominator
-/

namespace ZilberPink.Coordinates.GradingProjector

open Function Set Filter
open scoped Topology
noncomputable section

open Module Matrix
variable {r : ℕ} {B : ModelObj} {V : Variation B.M r} {Y : Subvariety B.X} {x : B.X}

open PointExcess
variable {f : ℕ → ℕ}

/-- A single denominator bound for the whole system. The filtered
rank of the certified space may exceed the true orbit dimension
by at most the base dimension. -/
def Uniform (V : Variation B.M r) (d : ℕ) : Prop :=
  ∃ N, ∀ x, Cert V x N (V.pointOrbitRank x+d)

theorem uniform_of_finite (h : V.FiniteOptima) {d : ℕ} (he : sdim (whole B.X) ≤ d) :
    Uniform V d := by
  obtain ⟨N,hN⟩ := uniform_of_optima (V:=V) (Y:=whole B.X) _ Subset.rfl (h _ (whole B.X).isClosed)
  exact ⟨N,fun x => (hN x (subset_univ _)).mono le_rfl (by omega)⟩

/-- Only the bases and variations of the two-fiber test are needed.
This estimate concerns one fiber at a time, with no quantification
over Zariski dense sets. -/
def Estimate : Prop :=
  ∀ (d : ℕ) (p : PrimeChart.Pol d) (hp : p ≠ 0), let M := AffinePrincipal.obj p hp
    ∀ W : WeightedVariation M.M 0, HasMonodromyRanks W → 4 ≤ W.r → 0 < d →
      W.V.data.p (whole M.X) = d → Uniform W.V d

theorem analytic_iff_estimate : AnalyticZilberPink ↔ Estimate := by
  constructor
  · intro h d p hp M W _ _ _ _
    have hZ := zilberPink_iff_moving_generic_bound.mpr (analyticZilberPink_iff_moving.mp h)
    exact uniform_of_finite ((zilberPink_iff_numerical_nondensity.mp hZ).finiteOptima M W.V)
      (AffinePrincipal.dimension p hp).le
  intro h
  apply analytic_of_denominators (smallOnRays_const 0)
  intro d p hp M W hm hr hd he
  obtain ⟨N,hN⟩ := h d p hp W hm hr hd he
  refine ⟨N,fun x hx => (hN x).mono le_rfl ?_⟩
  have ht := hx.2.2
  have hh : sdim (whole M.X) = (d:ℤ) := AffinePrincipal.dimension p hp
  rw [Variation.source_defect_sdim,hh] at ht
  unfold threshold at ht
  omega

end
end ZilberPink.Coordinates.GradingProjector
