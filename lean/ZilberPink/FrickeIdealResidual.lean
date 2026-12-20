import ZilberPink.FrickeIdealArithmetic
import ZilberPink.FrickeCartanTests
import ZilberPink.GroupRigidityArithmetic

/-!
# Remaining tests after the moving ideal and rigidity reductions
-/

namespace ZilberPink.Fuchsian

open Coordinates AffineLine PathCover Matrix RiemannCover.Inertia
noncomputable section

local notation "P" => Fricke.points

def ThreePointResidualTest {r : ℕ} (x : Space P) (W : Variation (model P) r) : Prop :=
  ThreePointMovingTest x W ∧
    (∀ (n : ℕ) (b : MeridianCircuit (planePoint x) n),
      2*r < ∑ i, (W.loopMatrices (classicalLine P) (planePoint x) (b.loop i) - 1).rank) ∧
    ∃ (s : ℕ) (V : Variation (model P) s) (D : V.MonodromySplit (smooth P) x),
      D.s = r ∧ HEq D.moving.variation W ∧ ¬ InvariantSmallIdeals D x

theorem ThreePointMovingTest.residual_or_arithmetic {r : ℕ} {x : Space P} {W : Variation (model P) r}
    (h : ThreePointMovingTest x W) (hx : IsAlgebraic ℚ (planePoint x).val) :
    ThreePointResidualTest x W ∨ ArithmeticConnection W := by
  classical
  obtain ⟨s,V,D,rfl,he⟩ := h.2.2.2.2
  have := eq_of_heq he
  subst W
  by_cases hi : InvariantSmallIdeals D x
  · exact Or.inr ((ArithmeticConnection.iff_moving D algebraic_zero_one).mp
      (ArithmeticConnection.three_point_ideals D x hx hi))
  by_cases hj : ∀ (n : ℕ) (b : MeridianCircuit (planePoint x) n),
      2*D.s < ∑ i, (D.moving.variation.loopMatrices (classicalLine P) (planePoint x) (b.loop i) - 1).rank
  · exact Or.inl ⟨h,hj,s,V,D,rfl,HEq.rfl,hi⟩
  push Not at hj
  obtain ⟨n,b,hb⟩ := hj
  exact Or.inr ((ArithmeticConnection.iff_moving D algebraic_zero_one).mp
    (GroupRigidity.arithmeticConnection b D algebraic_zero_one hx hb))

theorem exists_threePointConnection_residual_tests (x : Space P) (hx : IsAlgebraic ℚ (planePoint x).val) :
    ∃ L : ∀ r, Finset (Variation (model P) r),
      (∀ r W, W ∈ L r → ThreePointResidualTest x W) ∧
      (ThreePointConnections ↔ ∀ r W, W ∈ L r → ArithmeticConnection W) := by
  classical
  obtain ⟨L,hL,he⟩ := exists_threePointConnection_moving_tests x
  refine ⟨fun r => (L r).filter (ThreePointResidualTest x),?_,?_,?_⟩
  · exact fun r W h => (Finset.mem_filter.mp h).2
  · exact fun h r W hw => he.mp h r W (Finset.mem_filter.mp hw).1
  intro h
  refine he.mpr fun r W hw => ?_
  rcases (hL r W hw).residual_or_arithmetic hx with ht|ht
  · exact h r W (Finset.mem_filter.mpr ⟨hw,ht⟩)
  exact ht

end
end ZilberPink.Fuchsian
