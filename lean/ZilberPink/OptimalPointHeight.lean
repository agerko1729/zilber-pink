import ZilberPink.PointZilberPink
import ZilberPink.PointDropHeight

/-!
# An equivalent uniform height bound for optimal points
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

/-- Whole affine complements. Fixed Hodge structures are allowed.
Optimality uses the source defect, including for larger subvarieties. -/
def OptimalPointHeightBound : Prop :=
  ∀ (d : ℕ) (p : PrimeChart.Pol d) (hp : p ≠ 0),
    let B := AffinePrincipal.obj p hp
    ∀ (W : WeightedVariation B.M 0), W.V.data.p (whole B.X) = d →
      ∃ H : ℕ, ∀ x : B.X, point x ∈ optima W.V.data.e univ → W.V.intrinsicHeight (point x) ≤ H

theorem OptimalPointHeightBound.optimal (h : OptimalPointHeightBound) : AffineOptimalBound 0 := by
  intro d p hp B r V hw he
  obtain ⟨H,hH⟩ := h d p hp ⟨r,V,hw⟩ (he.trans (AffinePrincipal.dimension p hp))
  refine ⟨(closure (V.pointsBelow H))ᶜ,isClosed_closure.isOpen_compl,
    nonempty_compl.mpr (V.closure_pointsBelow_ne_univ H),fun x hx ho => le_of_not_gt fun ha => ?_⟩
  exact hx (subset_closure ⟨ha,hH x ho⟩)

theorem AffineOptimalBound.single (h : AffineOptimalBound 0) : AffineSingleBound := by
  intro d p hp B W _ _ _ _ _ he _
  have hd := AffinePrincipal.dimension p hp
  exact h.orbit_lt (d+1) B W.V W.weight (by rw [hd]; omega) (he.trans hd.symm)

/-- This equivalence does not bound the heights in general. -/
theorem analyticZilberPink_iff_optimal_point_height :
    AnalyticZilberPink ↔ OptimalPointHeightBound := by
  refine ⟨fun h d p hp W _ => ?_,fun h => analyticZilberPink_iff_single.mpr h.optimal.single⟩
  let B := AffinePrincipal.obj p hp
  have hr := zilberPink_iff_moving_generic_bound.mpr (analyticZilberPink_iff_moving.mp h)
  have hf := (zilberPink_iff_numerical_nondensity.mp hr).finiteOptima B W.V univ isClosed_univ
  have he : inside (univ : Set B.X) = univ := eq_univ_of_forall fun _ => subset_univ _
  rw [he] at hf
  obtain ⟨H,hH⟩ := (hf.image W.V.intrinsicHeight).bddAbove
  exact ⟨H,fun _ hx => hH (mem_image_of_mem _ hx)⟩

end
end ZilberPink.Coordinates
