import ZilberPink.PropagationResidual

/-!
# Open analytic and arithmetic inputs after the positive line reduction
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section


open Variation

/-- Existence of the underlying positive line is proved. These
two further conditions remain hypotheses. -/
def Variation.PositiveLine.Succeeds {B : ModelObj} {r : ℕ} {V : Variation B.M r} (P : V.PositiveLine) : Prop :=
  Nonempty ((P.R.transport P.x P.D P.H).Data P.J.moving.variation) ∧
    (P.D.HasIntegralInclusion P.J.moving.variation → ∃ L : P.D.MovingLift P.J, L.HasFlags)

def PositiveLineInputs : Prop :=
  ∀ (B : ModelObj) (r : ℕ) (V : Variation B.M r),
    (∀ z, Nonempty (FaithfulSpread B z)) →
    (sdim (whole B.X) = 1 ∧ V.data.p (whole B.X) = 1 ∨ 2 ≤ V.data.p (whole B.X)) →
    4 ≤ r → 2 ≤ V.data.a (whole B.X) → (∀ z, 4 ≤ V.monodromyDimension z) →
    ¬ V.HasCoverTarget → (∀ z (D : V.ResidualMonodromy z), 0 < D.s) →
    ∃ (z : B.X) (D : V.ResidualMonodromy z) (P : D.residual.variation.PositiveLine), P.Succeeds

theorem PositiveLineInputs.tests (h : PositiveLineInputs) : ResidualLineTests := by
  intro B r V hs hd hr ha hm hc hn
  obtain ⟨z,D,P,h⟩ := h B r V hs hd hr ha hm hc hn
  exact ⟨z,D,P.R,P.x,P.D,P.H.spread,_,P.H.family,P.R.transport P.x P.D P.H,P.J,h⟩

theorem atypicalLocus_of_positive_line_inputs (hl : PositiveLineInputs) (hp : ArithmeticPowerComparisons)
    (hg : HigherGeometryBeyondFiniteBoundary) : AtypicalLocusConjecture :=
  atypicalLocus_of_line_tests hl.tests hp hg
end
end ZilberPink.Coordinates
