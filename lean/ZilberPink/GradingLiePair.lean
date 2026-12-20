import ZilberPink.GradingLieDimension
import ZilberPink.GradingOrbitPair
import ZilberPink.CMHeightGrade
import ZilberPink.PairGainBound

/-!
# A linear-algebra test on the block grading of two Hodge fibers
-/

namespace ZilberPink.Coordinates.GradingLie

open Function Set Filter
open scoped Topology
noncomputable section

open Module
variable {r : ℕ} {w : ℤ} {B : ModelObj}

open HodgeSum JointGrowth AffinePrincipal

theorem pair_eq (W : WeightedVariation B.M w) (x y : B.X) :
    rank (block (fiber W.V x) (fiber W.V y)) - rank (fiber W.V x) = 2 * gain W [x] y := by
  let U := (W.freeze x).plus W
  have he : fiber U.V y = block (fiber W.V x) (fiber W.V y) :=
    Legendre.CM.grade_block W.V.weight W.V.label W.V.label
      (W.V.polarized x x (W.V.covers x)).basis (W.V.polarized y y (W.V.covers y)).basis
  have h : rank (block (fiber W.V x) (fiber W.V y)) = 2*((W.freeze x).plus W).V.pointOrbitRank y :=
    (congrArg rank he.symm).trans (rank_fiber U.V y)
  rw [h,rank_fiber,gain_pair,mul_sub]

/-- A conjectural inequality on the grading matrices. In its
conclusion the only operations on a matrix are to find its
rational linear relations, take spans and commutators and
compute a complex rank. -/
def MatrixTest : Prop :=
  ∀ (d : ℕ) (p : PrimeChart.Pol d) (hp : p ≠ 0), let B := obj p hp
    ∀ W : WeightedVariation B.M 0, PointExcess.HasMonodromyRanks W → 4 ≤ W.r → 0 < d →
    W.V.data.p (whole B.X) = d → ∀ (S : Set B.X), Dense S → ∀ z : B.X,
      ∃ x ∈ S, ∃ y ∈ S, rank (fiber W.V z) + rank (fiber W.V x) ≤
        rank (block (fiber W.V x) (fiber W.V y)) + 2*(d:ℤ)

theorem pairs_iff_matrices : ComplexPairs (fun _ => 0) ↔ MatrixTest := by
  constructor
  · intro h d p hp B W hm hr hd he S hs z
    obtain ⟨x,hx,y,hy,ht⟩ := h d p hp W hm hr hd he S hs
    change W.V.data.a (whole B.X) ≤ gain W [x] y + d + 0 at ht
    have hz := (rank_max W.V (whole B.X)).2 ⟨z,mem_univ _,rfl⟩
    change rank (fiber W.V z) ≤ 2 * W.V.data.a (whole B.X) at hz
    have hk := pair_eq W x y
    exact ⟨x,hx,y,hy,by omega⟩
  intro h d p hp B W hm hr hd he S hs
  obtain ⟨z,_,hz⟩ := (rank_max W.V (whole B.X)).1
  obtain ⟨x,hx,y,hy,ht⟩ := h d p hp W hm hr hd he S hs z
  have hk := pair_eq W x y
  change rank (fiber W.V z) = 2 * W.V.data.a (whole B.X) at hz
  refine ⟨x,hx,y,hy,?_⟩
  change W.V.data.a (whole B.X) ≤ gain W [x] y + d + 0
  omega

theorem analytic_iff_matrices : AnalyticZilberPink ↔ MatrixTest :=
  (JointGrowth.analyticZilberPink_iff_pairs (PointExcess.smallOnRays_const 0)).trans pairs_iff_matrices

end
end ZilberPink.Coordinates.GradingLie
