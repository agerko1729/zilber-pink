import ZilberPink.CFFamily
import ZilberPink.CFTransfer
import ZilberPink.SPPowerArithmetic
import ZilberPink.SPFamilyLaws

/-!
# Passing from arithmetic inputs on powers to complex inputs

The arithmetic hypothesis concerns one variation and its
external sums. No assertion of descent of individual optima
is made. The parameter selected for a closed complex input
need not be arithmetic.
-/

namespace ZilberPink.Coordinates.ModelObj

open Set

variable (B : ModelObj) {w : ℤ} (W : WeightedVariation B.M w)

/-- The arithmetic inputs tested here are the simultaneous
incidence conditions on all slots of a high power. -/
def ArithmeticPowerFinite : Prop :=
  ∀ (D : ModelObj), D.M.StableOverAlgebraics →
    ∀ (A : D.X → Set B.X), D.ClosedFamily B A →
      let m := (Order.height (whole D.X)).toNat + 1
      Chow.DefinedOverAlgebraics (D.power B m).M.chow ((D.packed B).input A m) →
        (optima (D.joint B W m).V.data.e (inside ((D.packed B).input A m))).Finite

theorem uniform_of_arithmetic_powers (hB : B.M.StableOverAlgebraics) (h : B.ArithmeticPowerFinite W)
    (D : ModelObj) (hD : D.M.StableOverAlgebraics) (A : D.X → Set B.X) (hc : D.ClosedFamily B A)
    (hi : ∀ (σ : ArithmeticAut) (d : D.X), hB.act σ '' A d = A (hD.act σ d)) :
    ∃ k : ℕ, ∀ d, (optima W.V.data.e (inside (A d))).Finite ∧
      (optima W.V.data.e (inside (A d))).ncard ≤ k := by
  apply D.uniform_optima_of_power B A W hc
  apply h D hD A hc
  exact D.input_definedOverAlgebraics B hD hB A hi _ (D.closed_inputs B A hc _)

theorem finiteOptima_of_arithmetic_powers (hB : B.M.StableOverAlgebraics) (h : B.ArithmeticPowerFinite W) :
    W.V.FiniteOptima := by
  intro A hA
  obtain ⟨D, R, b, hD, he, hclosed, hr⟩ := B.exists_coefficient_family hA
  obtain ⟨_, hu⟩ := B.uniform_of_arithmetic_powers W hB h D hD R hclosed (hr hB)
  exact he ▸ (hu b).1

end ZilberPink.Coordinates.ModelObj
