import ZilberPink.PropagationComparison
import ZilberPink.JointDominanceConclusion

/-!
# The residual realization test using a line and a horizontal lift
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section


open ProjectiveModel Energy.Characters

/-- One choice of the marked line and of both spreads suffices. -/
def Variation.HasLineTest {B : ModelObj} {r : ℕ} (V : Variation B.M r) : Prop :=
  ∃ (R : B.M.LineRestriction) (x : R.curve.C.X) (D : FaithfulSpread B (R.curve.f x))
    (E : FaithfulSpread R.curve.C x) (q : ℕ) (F : Family E.T.M.Points q)
    (T : R.Transport x D E F) (J : V.MonodromySplit B.smooth (R.curve.f x)),
    Nonempty (T.Data J.moving.variation) ∧
    (D.HasIntegralInclusion J.moving.variation → ∃ L : D.MovingLift J, L.HasFlags)

theorem Variation.HasLineTest.realization {B : ModelObj} {r : ℕ} {V : Variation B.M r}
    (h : V.HasLineTest) : Nonempty (V.MovingLoopRealization B.smooth) := by
  obtain ⟨_,_,_,_,_,_,T,J,⟨h⟩,hf⟩ := h
  exact T.realization_of_propagation J h hf

def ResidualLineTests : Prop :=
  ∀ (B : ModelObj) (r : ℕ) (V : Variation B.M r),
    (∀ z, Nonempty (FaithfulSpread B z)) →
    (sdim (whole B.X) = 1 ∧ V.data.p (whole B.X) = 1 ∨ 2 ≤ V.data.p (whole B.X)) →
    4 ≤ r → 2 ≤ V.data.a (whole B.X) → (∀ z, 4 ≤ V.monodromyDimension z) →
    ¬ V.HasCoverTarget → (∀ z (D : V.ResidualMonodromy z), 0 < D.s) →
    ∃ (z : B.X) (D : V.ResidualMonodromy z), D.residual.variation.HasLineTest

theorem ResidualLineTests.realizations (h : ResidualLineTests) : ResidualIdealRealizations := by
  intro B r V hs hd hr ha hm hc hn
  obtain ⟨z,D,hD⟩ := h B r V hs hd hr ha hm hc hn
  exact ⟨z,D,hD.realization⟩

theorem atypicalLocus_of_line_tests (hl : ResidualLineTests) (hp : ArithmeticPowerComparisons)
    (hg : HigherGeometryBeyondFiniteBoundary) : AtypicalLocusConjecture :=
  atypicalLocus_of_residual_ideals hl.realizations hp hg

end
end ZilberPink.Coordinates
