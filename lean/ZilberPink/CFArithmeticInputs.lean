import ZilberPink.CFComplexInputs

/-!
# Arithmetic and complex inputs for a class of pure variations

On stable models, finiteness for arithmetic inputs implies
finiteness for arbitrary closed inputs if the class of
variations is closed under the indicated external powers.
Stability describes the base coordinates only.
-/

namespace ZilberPink.Coordinates

variable {w : ℤ} (C : ∀ B : ModelObj, WeightedVariation B.M w → Prop)

/-- Only powers with one more slot than the parameter dimension
are required. -/
def ClosedUnderPowers : Prop :=
  ∀ (B : ModelObj) (W : WeightedVariation B.M w), B.M.StableOverAlgebraics → C B W →
    ∀ D : ModelObj, D.M.StableOverAlgebraics →
      let m := (Order.height (whole D.X)).toNat + 1
      C (D.power B m) (D.joint B W m)

theorem finiteOptima_iff_arithmetic (hp : ClosedUnderPowers C) :
    (∀ (B : ModelObj) (W : WeightedVariation B.M w), B.M.StableOverAlgebraics → C B W →
      W.V.FiniteOptima) ↔
    (∀ (B : ModelObj) (W : WeightedVariation B.M w), B.M.StableOverAlgebraics → C B W →
      ∀ A : Set B.X, Chow.DefinedOverAlgebraics B.M.chow A → (optima W.V.data.e (inside A)).Finite) := by
  constructor
  · intro h B W hs hW A hA
    have hn := B.M.coordinates_pos (Classical.arbitrary B.X)
    exact h B W hs hW A (B.M.isClosed_of_described (Chow.described_of_definedOverAlgebraics hn hA))
  · intro h B W hs hW
    apply B.finiteOptima_of_arithmetic_powers W hs
    intro D hD A _ m hd
    exact h (D.power B m) (D.joint B W m) (D.power_stable B hD hs m) (hp B W hs hW D hD) _ hd

end ZilberPink.Coordinates
