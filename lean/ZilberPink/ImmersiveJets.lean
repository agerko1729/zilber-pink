import ZilberPink.ImmersiveNonDensity

/-!
# Sufficient jet tests on generically immersive bases
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

def ImmersiveJetTests : Prop :=
  ∀ (B : ModelObj) (r : ℕ) (V : Variation B.M r),
    (∀ z, Nonempty (FaithfulSpread B z)) →
    0 < V.data.p (whole B.X) → V.data.p (whole B.X) = sdim (whole B.X) →
    V.data.p (whole B.X) < V.data.a (whole B.X) →
    4 ≤ r → (∀ z, 4 ≤ V.monodromyDimension z) →
    ∃ R : V.MovingLoopRealization B.smooth, R.B.DropJetPowers R.W

theorem CurveAndHigherJetTests.immersive (h : CurveAndHigherJetTests) : ImmersiveJetTests :=
  fun B r V hf hp he ha hr hm => h B r V hf (by omega) hr (by omega) hm

theorem ImmersiveJetTests.nondense (h : ImmersiveJetTests) : ImmersiveNonDensity := by
  intro B r V hf hp he ha hr hm
  obtain ⟨R,hR⟩ := h B r V hf hp he ha hr hm
  apply V.numerical_nondense_of_finiteOptima
  apply R.finiteOptima
  exact (R.B.arithmeticJointFinite_iff_powers R.W R.stable).mpr (hR.finite R.stable)

/-- The realizing arithmetic system and the power estimates
for it are premises. -/
theorem zilberPink_of_immersive_jets (h : ImmersiveJetTests) : ZilberPinkConjecture :=
  zilberPink_iff_immersive_nondensity.mpr h.nondense
end
end ZilberPink.Coordinates
