import ZilberPink.ShortPowerTest
import ZilberPink.ShortPowerMatch
import ZilberPink.MatchingLineTest

/-!
# Characterizing the test on the short power

The power in a pointwise orbit comparison may have
arbitrary length, varying with the point. Only the
comparison systems in the conclusion have a bound on
their generic period rank.
-/

namespace ZilberPink.Coordinates.ShortPower

open Set Function ModelObj WeightedVariation
noncomputable section
variable {A B : ModelObj} {w : ℤ} {d : ℕ} {V : WeightedVariation A.M w} {W : WeightedVariation B.M w}

def Matches (V : WeightedVariation A.M w) (W : WeightedVariation B.M w) : Prop :=
  ∀ x, ∃ k y, V.OrbitMatch (origin.joint B W k) x y

theorem Test.finite (h : Test d W) (hp : V.V.data.p (whole A.X) ≤ d) (hm : Matches V W) : V.V.FiniteOptima :=
  finite_of_matches V (origin.power B) (origin.joint B W) hp (h.powers origin) hm

theorem test_iff (d : ℕ) (W : WeightedVariation B.M w) : Test d W ↔
    ∀ (A : ModelObj) (V : WeightedVariation A.M w), V.V.data.p (whole A.X) ≤ d → Matches V W → V.V.FiniteOptima := by
  refine ⟨fun h _ _ hp hm => h.finite hp hm,fun h => inputs_iff.mpr ?_⟩
  intro A f hf hd
  let U := origin.joint B W (2 * (d+1))
  let T := pullback hf U
  apply h A T ((T.V.period_le_sdim _).trans hd)
  exact fun x => ⟨_,f x,U.orbitMatch_self (f x)⟩

end
end ZilberPink.Coordinates.ShortPower
