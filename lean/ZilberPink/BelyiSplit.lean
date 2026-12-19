import ZilberPink.BelyiCurves
import ZilberPink.AffineArithmeticConclusion

/-!
# Separating the three-point test from the higher-period rational test
-/

namespace ZilberPink.Coordinates

open Function Set
noncomputable section

open AffinePrincipal

def HigherRationalWholeTest : Prop :=
  ∀ (d : ℕ) (q : RationalPolynomial d) (hq : q ≠ 0),
    let B := obj (rationalMap d q) (rationalMap_ne hq)
    ∀ W : WeightedVariation B.M 0, 2 ≤ W.V.data.p (whole B.X) →
      (optima W.V.data.e (inside univ)).Finite

theorem rationalWholeTest_iff_threePoint_and_higher :
    RationalWholeTest ↔ ThreePointOptima ∧ HigherRationalWholeTest := by
  constructor
  · intro h
    refine ⟨threePointOptima_iff_arithmetic_curves.mpr (fun B hb _ _ V => h.finiteOptima B hb V),?_⟩
    exact fun d q hq W _ => h d q hq W
  rintro ⟨h₁,h₂⟩ d q hq W
  let B := obj (rationalMap d q) (rationalMap_ne hq)
  by_cases he : 2 ≤ W.V.data.p (whole B.X)
  · exact h₂ d q hq W he
  have hb : B.M.StableOverAlgebraics := stable _ (rationalMap_algebraic q) _
  exact h₁.arithmetic_period_one hb W.V (by omega) _ isClosed_univ

end
end ZilberPink.Coordinates
