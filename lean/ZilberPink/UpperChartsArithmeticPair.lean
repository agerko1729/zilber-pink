import ZilberPink.UpperChartsOrbit
import ZilberPink.UpperChartsShifted
import ZilberPink.UpperChartsArithmeticPoints
import ZilberPink.LegendreMoving
import ZilberPink.SmoothImmersion

/-!
# The simultaneous quadratic periods in the shifted elliptic pair

The three estimates in the arithmetic curve criterion are equivalent
here to finiteness of this concrete set and algebraicity of its
affine coordinates.
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates UpperCharts
open AffineLine

def simultaneousQuadratic : Set (Space triple) :=
  {x | QuadraticSlope (first.charts.value x x) ∧ QuadraticSlope (second.charts.value x x)}

theorem pair_drop_iff (x : Space triple) :
    pair.pointOrbitRank x + 2 ≤ pair.data.a (whole (Space triple)) ↔ x ∈ simultaneousQuadratic := by
  have hn : 0 ≤ pair.pointOrbitRank x := Filtered.rank_nonneg _ _
  have he : pair.pointOrbitRank x = 0 ↔ x ∈ simultaneousQuadratic :=
    first.directSum_zero_iff second (first.charts.covers x) (second.charts.covers x)
  rw [← he,(pair_ranks x).2.2]
  omega

theorem pair_numerical_iff (Z : Subvariety (Space triple)) :
    Z ∈ pair.data.numerical ↔ ∃ x ∈ simultaneousQuadratic, (Z : Set (Space triple)) = {x} := by
  rw [pair.numerical_curve_iff (sdim_whole triple).le (analyticCover triple (whole _))]
  exact exists_congr fun x => (and_congr_right fun _ => pair_drop_iff x).trans and_comm

theorem pair_locus_numerical : locus pair.data.numerical = simultaneousQuadratic := by
  rw [pair.locus_numerical_curve (sdim_whole triple).le (analyticCover triple (whole _))]
  exact Set.ext pair_drop_iff

theorem pair_jetTests_iff :
    pair.HasPointJetBounds ∧ pair.NumericalHeightBound ∧ base.NumericalBoundaryComparison pair ↔
      simultaneousQuadratic.Finite ∧ ∀ x ∈ simultaneousQuadratic, IsAlgebraic ℚ (coord x) := by
  have hp (x : base.X) : ∃ (d : ℕ) (L : base.M.ImmersedPlot (whole base.X) x d),
      Nonempty (pair.ArithmeticPatch L) := by
    obtain ⟨L⟩ := base.smooth.2.immersedPlot x
    exact ⟨_,L,⟨pairPatch L⟩⟩
  exact (ModelObj.point_jets_iff_finite_defined (B := base) (V := pair) stable (sdim_whole triple).le hp).trans
    (finite_defined_iff stable pair_numerical_iff)

end
end ZilberPink.Legendre
