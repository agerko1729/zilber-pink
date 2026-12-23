import ZilberPink.PropagationComparison
import ZilberPink.JointDominanceConclusion
import ZilberPink.PropagationPositive
import ZilberPink.RelativeLineCharacter

/-!
# Existence of positive induced characters for the residual realization problem
-/

/-!
## The residual realization test using a line and a horizontal lift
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

theorem atypicalLocus_of_line_tests (hl : ResidualLineTests) (hp : StablePowerFiniteness)
    (hg : HigherGeometryBeyondFiniteBoundary) : AtypicalLocusConjecture :=
  atypicalLocus_of_residual_ideals hl.realizations hp hg

end
end ZilberPink.Coordinates

/-! ## Existence of positive induced characters -/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section


open Energy.Characters

namespace Variation
variable {B : ModelObj} {r : ℕ} (V : Variation B.M r)

/-- A specified restriction, pair of spreads, and moving system to test. -/
structure PositiveLine where
  R : B.M.LineRestriction
  x : R.curve.C.X
  D : FaithfulSpread B (R.curve.f x)
  H : RelativeLine.Diagram R x D.toPointedSpread
  J : V.MonodromySplit B.smooth (R.curve.f x)
  positive : Positive (H.family.X (H.E.T.M.point H.E.b)) (R.q*J.s)
    ((R.transport x D H).label J.moving.variation).label

theorem exists_positive_residual_line (hs : ∀ z, Nonempty (FaithfulSpread B z))
    (hn : ∀ z (D : V.ResidualMonodromy z), 0 < D.s) :
    ∃ (z : B.X) (D : V.ResidualMonodromy z), Nonempty (D.residual.variation.PositiveLine) := by
  obtain ⟨R⟩ := B.M.exists_lineRestriction B.smooth
  let x := R.curve.C.M.value R.curve.w
  let z := R.curve.f x
  obtain ⟨D⟩ := V.exists_residualMonodromy z
  obtain ⟨J⟩ := D.residual.variation.exists_monodromySplit_smooth B.smooth z
  have hr : 0 < J.s := by rw [J.rank_eq,D.rank_eq]; exact hn z D
  have hp : 0 < J.moving.variation.data.p (whole B.X) := by
    by_contra! h
    have hm : J.E.space ⊔ J.F.space = D.residual.variation.monodromySpace z :=
      J.full.trans (congrArg EndHodge.subspace D.fullLie.symm)
    have hz := J.moving.variation.monodromyDimension_zero_of_period_zero z (le_antisymm h (Int.natCast_nonneg _))
    exact hr.ne' ((J.moving.monodromyDimension_of_split J.fixed hm J.disjoint).symm.trans hz)
  obtain ⟨S⟩ := hs z
  obtain ⟨H⟩ := RelativeLine.exists_diagram R x S.toPointedSpread
  exact ⟨z,D,R,x,S,H,J,H.positive_label _ (R.period_pos _ hp)⟩

end Variation
end
end ZilberPink.Coordinates
